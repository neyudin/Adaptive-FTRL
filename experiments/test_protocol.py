"""Check validation and interrupted writes with short, fabricated CSV records."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import protocol


def job(seed=1):
    return ["./bin/selfplay", "kuhn", "da", "20", str(seed), "per_decade=1"]


def rows(args):
    return [
        dict(protocol.job_key(args), t=str(t), gap="0.125", gap_util="0.5",
             train_sec=str(t / 1000), solver_steps=str(2 * t), residual="1e-8")
        for t in protocol.checkpoints(args)
    ]


class Validation(unittest.TestCase):
    def test_closing_checkpoint(self):
        self.assertEqual(protocol.checkpoints(job()), [1, 10, 20])
        protocol.validate(job(), rows(job()))
        protocol.validate(job(), rows(job())[-1:], final_only=True)

    def test_reject_incomplete_series(self):
        data = rows(job())
        for bad in (data[:-1], data[1:], data + [data[-1]], data[::-1], []):
            with self.assertRaises(ValueError):
                protocol.validate(job(), bad)

    def test_reject_invalid_records(self):
        for change in (dict(seed="7"), dict(eta_mult="4"), dict(method="ixomd"),
                       dict(gap="nan"), dict(gap="inf"), dict(gap_util="0.4"),
                       dict(gap="-0.05"), dict(gap="1.1", gap_util="4.4"),
                       dict(residual="1.01e-7"), dict(residual="-1e-11"),
                       dict(train_sec="0"), dict(solver_steps="1"), dict(rho=None),
                       dict(extra="10")):
            data = rows(job())
            data[-1].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                protocol.validate(job(), data)

    def test_sequence_count(self):
        args = ["./bin/layered", "comb", "8", "daterm", "20", "1"]
        row = dict(protocol.job_key(args), gap="0.25", t="20", train_sec="1",
                   solver_steps="15", sequences="44", residual="1e-9")
        protocol.validate(args, [row], final_only=True)
        with self.assertRaises(ValueError):
            protocol.validate(args, [dict(row, sequences="43")], final_only=True)


class Resume(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.directory = Path(workspace.name)

    def batch(self, run=True):
        return protocol.Batch(self.directory, "sample", job(), run=run)

    def test_interrupted_run_and_resume(self):
        jobs = [job(1), job(2), job(3)]
        with patch.object(protocol, "simulate", side_effect=[rows(job()), RuntimeError("stop")]):
            with self.assertRaisesRegex(RuntimeError, "stop"):
                self.batch().request(jobs, workers=1)
        with contextlib.redirect_stdout(io.StringIO()):
            with patch.object(protocol, "simulate", side_effect=rows) as rerun:
                result = self.batch().request(jobs, workers=1)
            self.assertEqual([c.args[0] for c in rerun.call_args_list], jobs[1:])
            self.assertEqual(result, [0.125] * 3)
            archive = self.batch(run=False)
            self.assertEqual(archive.request(jobs, workers=1), result)
            self.assertEqual(archive.finish(), 3)
        self.assertFalse((self.directory / "sample.tmp").exists())

    def test_atomic_replace(self):
        with contextlib.redirect_stdout(io.StringIO()), patch.object(protocol, "simulate", side_effect=rows):
            self.batch().request([job()], workers=1)
            path = self.directory / "sample.csv"
            original = path.read_bytes()
            with patch.object(Path, "replace", side_effect=OSError("interrupted write")):
                with self.assertRaisesRegex(OSError, "interrupted"):
                    self.batch().request([job(), job(2)], workers=1)
            self.assertEqual(path.read_bytes(), original)
            self.assertEqual(self.batch().request([job(), job(2)], workers=1), [0.125, 0.125])

    def test_exact_membership(self):
        with contextlib.redirect_stdout(io.StringIO()), patch.object(protocol, "simulate", side_effect=rows):
            self.batch().request([job(), job(2)], workers=1)
        archive = self.batch(run=False)
        archive.request([job()], workers=1)
        with self.assertRaisesRegex(ValueError, "unexpected run"):
            archive.finish()
        with self.assertRaisesRegex(ValueError, "duplicate job"):
            archive.request([job()], workers=1)
        with self.assertRaisesRegex(ValueError, "missing run"):
            self.batch(run=False).request([job(3)], workers=1)


if __name__ == "__main__":
    unittest.main()
