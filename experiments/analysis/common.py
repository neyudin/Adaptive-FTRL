"""Shared helpers for the analysis scripts: loading runs and confidence intervals."""
import math
import os

import numpy as np
import pandas as pd
from scipy import stats

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
# check_results.py redirects the tables to a scratch directory through these variables
GENERATED = os.environ.get("DAFTRL_GENERATED", os.path.join(HERE, "..", "..", "generated"))
SUMMARIES = os.environ.get("DAFTRL_SUMMARIES", DATA)
FIGURES = os.path.join(HERE, "..", "..", "figures")

METHOD_LABEL = {
    "da": "DA-FTRL",
    "daterm": "DA-FTRL, terminal",
    "adaptive": "Adaptive FTRL",
    "ixomd": "IXOMD",
    "balanced": "Balanced FTRL",
}
GAME_LABEL = {"kuhn": "Kuhn poker", "leduc": "Leduc poker", "liars4": "Liar's dice"}


def load(name):
    """Reads data/<name>.csv; returns None if the file does not exist."""
    path = os.path.join(DATA, name + ".csv")
    if not os.path.exists(path):
        return None
    return pd.read_csv(path)


def final_rows(df):
    """Rows at the end of each run (t == T)."""
    return df[df["t"] == df["T"]].copy()


def mean_ci(values, level=0.95):
    """Mean and half-width of the two-sided Student-t confidence interval."""
    x = np.asarray(values, dtype=float)
    n = len(x)
    m = float(x.mean())
    if n < 2:
        return m, float("nan"), n
    half = float(stats.t.ppf(0.5 + level / 2, n - 1) * x.std(ddof=1) / math.sqrt(n))
    return m, half, n


def summarize(df, keys, value="gap"):
    """Mean, CI half-width and number of seeds of `value` for each group."""
    rows = []
    for key, grp in df.groupby(keys, sort=True):
        key = key if isinstance(key, tuple) else (key,)
        m, half, n = mean_ci(grp[value])
        rows.append(dict(zip(keys, key), mean=m, ci=half, n=n))
    return pd.DataFrame(rows)


def fmt_pm(mean, half, scale=100.0):
    """LaTeX 'mean +/- half' with a number of decimals that resolves the half-width."""
    m, h = mean * scale, half * scale
    dec = 2 if m < 10 else 1
    if h < 0.5 * 10 ** (-dec):
        dec += 1
    return f"{m:.{dec}f}", f"{h:.{dec}f}"


def write_text(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    print("wrote", os.path.relpath(path, os.path.join(HERE, "..", "..")))
