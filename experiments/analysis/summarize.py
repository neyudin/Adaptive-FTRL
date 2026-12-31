#!/usr/bin/env python3
"""Summaries of all experiments: LaTeX tables in generated/ and CSV summaries in data/.

Every number that the paper quotes from an experiment is produced here, either
as a table row or as a macro in generated/numbers.tex. Gaps are means over
seeds with two-sided 95% Student-t confidence intervals.
"""
import math
import os
import sys

import numpy as np
import pandas as pd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (DATA, GENERATED, SUMMARIES, GAME_LABEL, METHOD_LABEL, final_rows, fmt_pm, load, mean_ci,
                    summarize, write_text)

UNKNOWN = ["da", "adaptive", "ixomd"]          # methods that do not use the tree
ORDER = ["da", "adaptive", "ixomd", "balanced"]
macros = {}


def tnum(T):
    e = int(round(math.log10(T)))
    return f"$10^{e}$" if abs(T - 10 ** e) < 1e-9 * T else f"${T:,}$".replace(",", "{,}")


def cell(mean, half, bold):
    m, h = fmt_pm(mean, half)
    core = f"\\mathbf{{{m}}}" if bold else m
    return f"${core}\\pm{h}$"


# ----------------------------------------------------------------------------- benchmarks
def bench_tables():
    df = load("bench")
    if df is None:
        return
    fin = final_rows(df)
    s = summarize(fin, ["game", "T", "method"])
    s.to_csv(os.path.join(SUMMARIES, "summary_bench.csv"), index=False)
    rows = []
    short = {"kuhn": "Kuhn", "leduc": "Leduc", "liars4": "Liar's dice"}
    # budgets beyond the benchmark batch at which all three methods without the tree were run
    la = load("large_budgets")
    extra = summarize(final_rows(la), ["game", "T", "method"]) if la is not None else None
    for game in ["kuhn", "leduc", "liars4"]:
        sg = s[s["game"] == game]
        first = True
        for T in sorted(sg["T"].unique()):
            st = sg[sg["T"] == T].set_index("method")
            if not all(m in st.index and st.loc[m, "n"] >= 3 for m in ORDER):
                continue
            best = min(UNKNOWN, key=lambda m: st.loc[m, "mean"])
            cells = [cell(st.loc[m, "mean"], st.loc[m, "ci"], m == best) for m in ORDER]
            rows.append(("\\addlinespace\n" if first and rows else "")
                        + f"{short[game] if first else ''} & {tnum(T)} & " + " & ".join(cells) + " \\\\")
            first = False
            k = int(round(math.log10(T)))
            for m in ORDER:
                macros[f"gap{game}{m}T{k}"] = f"{100 * st.loc[m, 'mean']:.2f}"
            macros[f"ratio{game}adaptiveT{k}"] = f"{st.loc['adaptive', 'mean'] / st.loc['da', 'mean']:.1f}"
            macros[f"ratio{game}ixomdT{k}"] = f"{st.loc['ixomd', 'mean'] / st.loc['da', 'mean']:.1f}"
            macros[f"ratio{game}balancedT{k}"] = f"{st.loc['da', 'mean'] / st.loc['balanced', 'mean']:.2f}"
            # by how many percent the gap of Adaptive FTRL / Balanced FTRL is below that of DA-FTRL
            macros[f"adaptivebelow{game}T{k}"] = f"{100 * (1 - st.loc['adaptive', 'mean'] / st.loc['da', 'mean']):.0f}"
            macros[f"balancedbelow{game}T{k}"] = f"{100 * (1 - st.loc['balanced', 'mean'] / st.loc['da', 'mean']):.0f}"
        if extra is not None:
            eg = extra[extra["game"] == game]
            for T in sorted(set(eg["T"].unique()) - set(sg["T"].unique())):
                st = eg[eg["T"] == T].set_index("method")
                if not all(m in st.index and st.loc[m, "n"] >= 5 for m in UNKNOWN):
                    continue
                best = min(UNKNOWN, key=lambda m: st.loc[m, "mean"])
                cells = [cell(st.loc[m, "mean"], st.loc[m, "ci"], m == best) for m in UNKNOWN] + ["--"]
                rows.append(f" & {tnum(T)} & " + " & ".join(cells) + " \\\\")
    write_text(os.path.join(GENERATED, "tab_bench.tex"), "\n".join(rows) + "\n")
    macros["benchseeds"] = str(int(s[s["T"] <= 10 ** 6]["n"].min()))
    res = fin.groupby("method")["residual"].max()
    macros["maxresidual"] = f"{max(res.get('da', 0), res.get('balanced', 0)):.1e}".replace("e-0", "\\cdot10^{-").replace("e-", "\\cdot10^{-") + "}"


# ----------------------------------------------------------------------------- sensitivity
def tune_table():
    """Rate and offset multipliers chosen in hindsight, per method, game and budget."""
    bench = load("bench")
    rows = []
    for name in ("tune", "tune_1e6"):
        df = load(name)
        if df is None:
            continue
        fin = final_rows(df)
        for (game, T), g in fin.groupby(["game", "T"]):
            for m in ORDER:
                gm = g[g["method"] == m]
                if gm.empty:
                    continue
                s = summarize(gm, ["eta_mult", "gamma_mult"])
                s = s[s["n"] >= 3]
                if s.empty:
                    continue
                pres = s[(s["eta_mult"] == 1) & (s["gamma_mult"] == 1)]
                if len(pres):
                    pm, pc = float(pres["mean"].iloc[0]), float(pres["ci"].iloc[0])
                elif bench is not None:
                    # a subgrid without the prescribed point: the benchmark runs with the same seeds
                    b = final_rows(bench)
                    b = b[(b["game"] == game) & (b["T"] == T) & (b["method"] == m) & b["seed"].isin(gm["seed"].unique())]
                    pm, pc, _ = mean_ci(b["gap"]) if len(b) >= 3 else (float("nan"), float("nan"), 0)
                else:
                    pm, pc = float("nan"), float("nan")
                best = s.loc[s["mean"].idxmin()]
                bm, bc, be, bg = float(best["mean"]), float(best["ci"]), float(best["eta_mult"]), float(best["gamma_mult"])
                if not math.isnan(pm) and pm <= bm:
                    bm, bc, be, bg = pm, pc, 1.0, 1.0
                rows.append(dict(game=game, T=T, method=m, prescribed=pm, prescribed_ci=pc, best=bm, best_ci=bc,
                                 best_rate=be, best_offset=bg, configs=len(s) + (0 if len(pres) else 1)))
    if not rows:
        return
    t = pd.DataFrame(rows)
    t.to_csv(os.path.join(SUMMARIES, "summary_tune.csv"), index=False)

    def mult(v):
        # the multipliers are powers of four; the result files store them with six significant digits
        return f"{round(v)}" if v >= 1 else f"1/{round(1 / v)}"

    out = []
    for game in ["kuhn", "leduc", "liars4"]:
        for T in sorted(t["T"].unique()):
            tt = t[(t["game"] == game) & (t["T"] == T)].set_index("method")
            if tt.empty:
                continue
            unk = [m for m in UNKNOWN if m in tt.index]
            best_pres = min(unk, key=lambda m: tt.loc[m, "prescribed"]) if unk else None
            best_tuned = min(unk, key=lambda m: tt.loc[m, "best"]) if unk else None
            first = True
            k = int(round(math.log10(T)))
            for m in ORDER:
                if m not in tt.index:
                    continue
                r = tt.loc[m]
                pres = cell(r["prescribed"], r["prescribed_ci"], m == best_pres)
                tuned = cell(r["best"], r["best_ci"], m == best_tuned)
                par = f"${mult(r['best_rate'])}$, ${mult(r['best_offset'])}$"
                out.append(("\\addlinespace\n" if first and out else "")
                           + f"{GAME_LABEL[game] if first else ''} & {tnum(T) if first else ''} & {METHOD_LABEL[m]} & {pres} & {tuned} & {par} \\\\")
                first = False
                macros[f"tuned{game}{m}T{k}"] = f"{100 * r['best']:.2f}"
                macros[f"tunedgain{game}{m}T{k}"] = f"{r['prescribed'] / r['best']:.1f}"
            if "da" in tt.index:
                for m in ("adaptive", "ixomd"):
                    if m in tt.index:
                        macros[f"tunedratio{game}{m}T{k}"] = f"{tt.loc[m, 'best'] / tt.loc['da', 'best']:.2f}"
    write_text(os.path.join(GENERATED, "tab_tune.tex"), "\n".join(out) + "\n")
    # summary numbers for the text
    unk = t[t["method"].isin(UNKNOWN)]
    wins = rows_n = 0
    shortfall = []
    for (game, T), g in unk.groupby(["game", "T"]):
        g = g.set_index("method")
        if "da" not in g.index or len(g) < 2:
            continue
        rows_n += 1
        best_other = g.drop(index="da")["best"].min()
        if g.loc["da", "best"] <= best_other:
            wins += 1
        else:
            shortfall.append(g.loc["da", "best"] / best_other - 1)
    macros["tunedrows"], macros["tunedwins"] = str(rows_n), str(wins)
    macros["tunedshortfall"] = f"{100 * max(shortfall):.0f}" if shortfall else "0"
    for m in ORDER:
        gm = t[t["method"] == m]
        if len(gm):
            gain = gm["prescribed"] / gm["best"]
            macros[f"tunedgainmin{m}"], macros[f"tunedgainmax{m}"] = f"{gain.min():.1f}", f"{gain.max():.1f}"
    small = t[t["best_offset"] <= 1.01 / 256]
    macros["tunedcases"], macros["tunedsmalloffset"] = str(len(t)), str(len(small))
    macros["tunedmaxoffset"] = "1/%d" % round(1 / t["best_offset"].max()) if t["best_offset"].max() < 1 else "1"
    macros["tunededgeoffset"] = str(int((t["best_offset"] <= 1.01 / 4096).sum()))


# ----------------------------------------------------------------------------- ablations
def ablation_table():
    ab, be = load("ablate"), load("bench")
    if ab is None or be is None:
        return
    fa, fb = final_rows(ab), final_rows(be)
    out, rows = [], []
    unit_factors, kappa_factors = [], []
    for game in ["kuhn", "leduc", "liars4"]:
        for T in sorted(fa[fa["game"] == game]["T"].unique()):
            base = fb[(fb["game"] == game) & (fb["T"] == T) & (fb["method"] == "da")]["gap"]
            g = fa[(fa["game"] == game) & (fa["T"] == T)]
            # the unit-prior runs carry kappa = 1; the kappa = sqrt(I) runs carry kappa = -1
            sq = g[g["kappa"] == -1]["gap"]
            up = g[g["kappa"] == 1]["gap"]
            if len(base) < 3 or len(sq) < 3 or len(up) < 3:
                continue
            cells = []
            best = min((base.mean(), 0), (sq.mean(), 1), (up.mean(), 2))[1]
            for i, v in enumerate((base, sq, up)):
                m, h, n = mean_ci(v)
                cells.append(cell(m, h, i == best))
                rows.append(dict(game=game, T=T, variant=["default", "kappa_sqrtI", "unit_prior"][i], mean=m, ci=h, n=n))
            out.append(f"{GAME_LABEL[game]} & {tnum(T)} & " + " & ".join(cells) + " \\\\")
            macros[f"ablunit{game}T{int(round(math.log10(T)))}"] = f"{up.mean() / base.mean():.1f}"
            unit_factors.append(up.mean() / base.mean()); kappa_factors.append(sq.mean() / base.mean())
    pd.DataFrame(rows).to_csv(os.path.join(SUMMARIES, "summary_ablate.csv"), index=False)
    if unit_factors:
        macros["ablunitmin"], macros["ablunitmax"] = f"{min(unit_factors):.1f}", f"{max(unit_factors):.1f}"
        macros["ablkappamin"], macros["ablkappamax"] = f"{min(kappa_factors):.2f}", f"{max(kappa_factors):.2f}"
    write_text(os.path.join(GENERATED, "tab_ablate.tex"), "\n".join(out) + "\n")


def pool_table():
    df = load("pool")
    if df is None:
        return
    fin = final_rows(df)
    s = summarize(fin, ["signals", "pooled"])
    s.to_csv(os.path.join(SUMMARIES, "summary_pool.csv"), index=False)
    out = []
    for sig in sorted(s["signals"].unique()):
        a = s[(s["signals"] == sig) & (s["pooled"] == 1)].iloc[0]
        b = s[(s["signals"] == sig) & (s["pooled"] == 0)].iloc[0]
        # Compare unrounded means. Even at m = 1 the two solves can differ numerically.
        out.append(f"${int(sig)}$ & ${2 * int(sig)}$ & {cell(a['mean'], a['ci'], a['mean'] <= b['mean'])} & "
                   f"{cell(b['mean'], b['ci'], b['mean'] <= a['mean'])} \\\\")
    write_text(os.path.join(GENERATED, "tab_pool.tex"), "\n".join(out) + "\n")


# ----------------------------------------------------------------------------- budgets to target
def to_target(name, target):
    """Smallest budget on the doubling grid whose mean final gap is at most the target."""
    df = load(name)
    if df is None:
        return None
    fin = final_rows(df)
    s = summarize(fin, ["H", "method", "T"])
    rows = []
    for (H, m), g in s.groupby(["H", "method"]):
        g = g.sort_values("T")
        ok = g[(g["mean"] <= target) & (g["n"] >= 5)]
        rows.append(dict(H=H, method=m, reached=len(ok) > 0, T=int(ok["T"].iloc[0]) if len(ok) else int(g["T"].max()),
                         gap=float(ok["mean"].iloc[0]) if len(ok) else float(g["mean"].iloc[-1])))
    return pd.DataFrame(rows)


def slope(t, method):
    g = t[(t["method"] == method) & t["reached"]]
    if len(g) < 3:
        return float("nan")
    return float(np.polyfit(np.log(g["H"]), np.log(g["T"]), 1)[0])


def budget_tables():
    def fmtT(r):
        v = f"{r['T']:,}".replace(",", "{,}")
        return f"${v}$" if r["reached"] else f"$>{v}$"

    t = to_target("comb_search", 0.0625)
    if t is not None:
        t.to_csv(os.path.join(SUMMARIES, "summary_comb_search.csv"), index=False)
        methods = ["daterm", "da", "adaptive", "ixomd", "balanced"]
        out = []
        for H in sorted(t["H"].unique()):
            th = t[t["H"] == H].set_index("method")
            cand = [m for m in methods[:4] if m in th.index and th.loc[m, "reached"]]
            tmin = min(th.loc[m, "T"] for m in cand) if cand else None
            cells = []
            for m in methods:
                if m not in th.index:
                    cells.append("--")
                else:
                    c = fmtT(th.loc[m])
                    cells.append(c.replace("$", "$\\mathbf{", 1)[:-1] + "}$" if m in cand and th.loc[m, "T"] == tmin else c)
            out.append(f"${int(H)}$ & " + " & ".join(cells) + " \\\\")
        sl = [slope(t, m) for m in methods]
        out.append("\\midrule\nfitted exponent & " + " & ".join("--" if math.isnan(v) else f"${v:.2f}$" for v in sl) + " \\\\")
        write_text(os.path.join(GENERATED, "tab_comb.tex"), "\n".join(out) + "\n")
        for m, v in zip(methods, sl):
            if not math.isnan(v):
                macros[f"combslope{m}"] = f"{v:.1f}"
    out, profile_wins = [], 0
    for game, name in (("rootrep", "profile_rootrep"), ("late", "profile_late")):
        t = to_target(name, 0.0625)
        if t is None:
            continue
        t.to_csv(os.path.join(SUMMARIES, f"summary_{name}.csv"), index=False)
        methods = ["da", "adaptive", "ixomd", "balanced"]
        first = True
        for H in sorted(t["H"].unique()):
            th = t[t["H"] == H].set_index("method")
            cand = [m for m in methods[:3] if m in th.index and th.loc[m, "reached"]]
            tmin = min(th.loc[m, "T"] for m in cand) if cand else None
            profile_wins += int("da" in cand and th.loc["da", "T"] == tmin)
            cells = []
            for m in methods:
                if m not in th.index:
                    cells.append("--")
                else:
                    c = fmtT(th.loc[m])
                    # bold marks the smallest budget among the methods without the tree (ties included)
                    cells.append(c.replace("$", "$\\mathbf{", 1)[:-1] + "}$" if m in cand and th.loc[m, "T"] == tmin else c)
            label = {"rootrep": "early choice", "late": "late choice"}[game]
            out.append(("\\addlinespace\n" if first and out else "") + f"{label if first else ''} & ${int(H)}$ & " + " & ".join(cells) + " \\\\")
            first = False
        sl = [slope(t, m) for m in methods]
        out.append(" & exponent & " + " & ".join("--" if math.isnan(v) else f"${v:.2f}$" for v in sl) + " \\\\")
        for m, v in zip(methods, sl):
            if not math.isnan(v):
                macros[f"{game}slope{m}"] = f"{v:.1f}"
    if out:
        write_text(os.path.join(GENERATED, "tab_profile.tex"), "\n".join(out) + "\n")
        macros["profilewins"] = str(profile_wins)


def comb_budget_macros():
    df = load("comb_budgets")
    if df is None:
        return
    s = summarize(final_rows(df), ["T", "method"])
    s.to_csv(os.path.join(SUMMARIES, "summary_comb_budgets.csv"), index=False)
    for T in sorted(s["T"].unique()):
        st = s[s["T"] == T].set_index("method")
        if "daterm" in st.index and "adaptive" in st.index:
            macros[f"combratioT{T}"] = f"{st.loc['adaptive', 'mean'] / st.loc['daterm', 'mean']:.0f}"


def large_budget_table():
    """Gap and training time on the two larger card games, including budgets of 10^7 and 10^8 for the path updates."""
    be, la = load("bench"), load("large_budgets")
    if be is None or la is None:
        return
    fin = pd.concat([final_rows(be), final_rows(la)], ignore_index=True)
    s = summarize(fin, ["game", "method", "T"])
    sec = summarize(fin, ["game", "method", "T"], value="train_sec").rename(columns={"mean": "sec"})
    s = s.merge(sec[["game", "method", "T", "sec"]], on=["game", "method", "T"])
    s = s[s["n"] >= 5]
    s.to_csv(os.path.join(SUMMARIES, "summary_large_budgets.csv"), index=False)

    def seconds(v):
        return f"${v:.2f}$" if v < 10 else f"${v:.0f}$"

    budgets = [10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8]
    out = []
    for game in ["leduc", "liars4"]:
        sg = s[(s["game"] == game) & (s["T"].isin(budgets))].set_index(["method", "T"])
        # champion at each budget among the methods that do not know the tree
        best = {}
        for T in budgets:
            cand = [(sg.loc[(m, T), "mean"], m) for m in UNKNOWN if (m, T) in sg.index]
            if len(cand) == len(UNKNOWN):   # only where all three were run
                best[T] = min(cand)[1]
        if out:
            out.append("\\addlinespace")
        first_game = True
        for m in ORDER:
            if not any((m, T) in sg.index for T in budgets):
                continue
            gaps, secs = [], []
            for T in budgets:
                if (m, T) in sg.index:
                    r = sg.loc[(m, T)]
                    k = int(round(math.log10(T)))
                    gaps.append(cell(r["mean"], r["ci"], best.get(T) == m))
                    secs.append(seconds(r["sec"]))
                    macros[f"gap{game}{m}T{k}"] = f"{100 * r['mean']:.2f}"
                    macros[f"sec{game}{m}T{k}"] = f"{r['sec']:.0f}" if r["sec"] >= 10 else f"{r['sec']:.2g}"
                else:
                    gaps.append("--")
                    secs.append("--")
            out.append(f"{GAME_LABEL[game] if first_game else ''} & {METHOD_LABEL[m]} & " + " & ".join(gaps) + " & " + " & ".join(secs) + " \\\\")
            first_game = False
    write_text(os.path.join(GENERATED, "tab_large.tex"), "\n".join(out) + "\n")
    # ratios at 10^7 episodes, where DA-FTRL was run on the two larger games as well
    for game in ["leduc", "liars4"]:
        sg = s[s["game"] == game].set_index(["method", "T"])
        if ("da", 10 ** 7) in sg.index:
            for m in ("adaptive", "ixomd"):
                if (m, 10 ** 7) in sg.index:
                    macros[f"ratio{game}{m}T7"] = f"{sg.loc[(m, 10 ** 7), 'mean'] / sg.loc[('da', 10 ** 7), 'mean']:.1f}"
            macros[f"hours{game}daT8"] = f"{10 * sg.loc[('da', 10 ** 7), 'sec'] / 3600:.1f}"
            macros[f"us{game}daT7"] = f"{sg.loc[('da', 10 ** 7), 'sec'] / 10:.0f}"   # microseconds per episode
    # Budget at which a path-update method reaches the gap of DA-FTRL at 10^6 episodes,
    # by interpolation in log-log scale between its runs at 10^7 and 10^8 episodes.
    for game in ["leduc", "liars4"]:
        sg = s[s["game"] == game].set_index(["method", "T"])
        if ("da", 10 ** 6) not in sg.index:
            continue
        target, da_sec = sg.loc[("da", 10 ** 6), "mean"], sg.loc[("da", 10 ** 6), "sec"]
        for m in ("adaptive", "ixomd"):
            if (m, 10 ** 7) not in sg.index or (m, 10 ** 8) not in sg.index:
                continue
            g7, g8 = sg.loc[(m, 10 ** 7), "mean"], sg.loc[(m, 10 ** 8), "mean"]
            if not g7 > target > g8:
                continue
            tstar = 10 ** (7 + math.log(g7 / target) / math.log(g7 / g8))
            macros[f"episoderatio{game}{m}"] = f"{tstar / 10 ** 6:.0f}"
            macros[f"timeratio{game}{m}"] = f"{da_sec / (tstar * sg.loc[(m, 10 ** 8), 'sec'] / 10 ** 8):.0f}"


# ----------------------------------------------------------------------------- timing
def timing_table():
    df, info = load("timing"), None
    path = os.path.join(DATA, "gameinfo.csv")
    if df is None or not os.path.exists(path):
        return
    info = pd.read_csv(path)
    fin = final_rows(df)
    names = {"kuhn": "Kuhn poker", "liars3": "Liar's dice, 3 sides", "leduc": "Leduc poker",
             "liars4": "Liar's dice, 4 sides", "liars5": "Liar's dice, 5 sides"}
    out, per_action = [], []
    for game in ["kuhn", "liars3", "leduc", "liars4", "liars5"]:
        g = fin[fin["game"] == game].set_index("method")
        if g.empty or "da" not in g.index:
            continue
        gi = info[info["game"] == game]
        acts = "/".join(str(int(v)) for v in gi["actions"])
        us = {m: 1e6 * g.loc[m, "train_sec"] / g.loc[m, "T"] for m in g.index}
        steps = g.loc["da", "solver_steps"] / (2.0 * g.loc["da", "T"])
        out.append(f"{names[game]} & {acts} & ${us['da']:.1f}$ & ${steps:.2f}$ & ${us.get('balanced', float('nan')):.1f}$ & "
                   f"${us.get('adaptive', float('nan')):.2f}$ & ${us.get('ixomd', float('nan')):.2f}$ \\\\")
        macros[f"us{game}da"] = f"{us['da']:.0f}"
        # Normalize by iterations per player and the sum of mean component sizes.
        comp = float((gi["actions"] / gi["root_sets"]).sum())
        per_action.append(us["da"] / (steps * comp))
        macros[f"steps{game}da"] = f"{steps:.1f}"
        if "adaptive" in us and "ixomd" in us:
            macros[f"costratio{game}adaptive"] = f"{us['da'] / us['adaptive']:.0f}"
            macros[f"costratio{game}ixomd"] = f"{us['da'] / us['ixomd']:.0f}"
    write_text(os.path.join(GENERATED, "tab_timing.tex"), "\n".join(out) + "\n")
    if per_action:
        macros["peractionmin"], macros["peractionmax"] = f"{min(per_action):.2f}", f"{max(per_action):.2f}"


def uniform_gaps():
    """Gap of uniform play on the card games (from the game sizes file)."""
    path = os.path.join(DATA, "gameinfo.csv")
    if not os.path.exists(path):
        return
    info = pd.read_csv(path).drop_duplicates("game").set_index("game")
    for game in ("kuhn", "leduc", "liars4"):
        if game in info.index:
            macros[f"uniformgap{game}"] = f"{info.loc[game, 'uniform_gap']:.3f}"


def total_hours():
    """Training time of all runs in the result files, in core-hours."""
    total = 0.0
    for name in sorted(os.listdir(DATA)):
        if name.endswith(".csv") and not name.startswith("summary_") and name != "gameinfo.csv":
            df = pd.read_csv(os.path.join(DATA, name))
            total += float(final_rows(df)["train_sec"].sum())
    macros["totalhours"] = f"{total / 3600:.1f}"


if __name__ == "__main__":
    uniform_gaps()
    total_hours()
    bench_tables()
    tune_table()
    ablation_table()
    pool_table()
    budget_tables()
    comb_budget_macros()
    large_budget_table()
    timing_table()
    # LaTeX macro names cannot contain digits: spell them out in place
    words = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"]
    lines = []
    for k, v in sorted(macros.items()):
        name = "".join(words[int(ch)] if ch.isdigit() else ch for ch in k)
        lines.append(f"\\newcommand{{\\num{name}}}{{{v}}}")
    write_text(os.path.join(GENERATED, "numbers.tex"), "\n".join(lines) + "\n")
