#!/usr/bin/env python3
"""Figures of the experimental section, saved as vector PDF in figures/.

    python3 analysis/plots.py

Each function returns the matplotlib figure, so that the layout can be checked
before saving. Points are means over seeds, bars are 95% Student-t confidence
intervals. Every budget is a separate run.
"""
import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import FIGURES, final_rows, load, summarize

# text sizes in points at the printed size: titles and axis labels, legend, ticks
BASE, SMALL, TICK = 8, 7, 7
STYLE = {
    "daterm": dict(color="#1F4E79", marker="o", ls="-", lw=1.8, ms=4.5, zorder=5, label="DA-FTRL, terminal"),
    "da": dict(color="#5B9BD5", marker="s", ls="--", lw=1.3, ms=3.8, zorder=4, label="DA-FTRL, all stages"),
    "adaptive": dict(color="#B8651B", marker="^", ls="-", lw=1.2, ms=4, zorder=3, label="Adaptive FTRL"),
    "ixomd": dict(color="#7B4F9D", marker="v", ls="-", lw=1.2, ms=4, zorder=3, label="IXOMD"),
    "balanced": dict(color="#6B6B6B", marker="D", ls=":", lw=1.2, ms=3.4, zorder=2, label="Balanced FTRL (tree known)"),
}


def apply_style():
    plt.rcParams.update({
        "font.family": "serif", "font.serif": ["Liberation Serif", "Times New Roman", "DejaVu Serif"],
        "mathtext.fontset": "stix", "font.size": BASE, "axes.titlesize": BASE, "axes.labelsize": BASE,
        "legend.fontsize": SMALL, "xtick.labelsize": TICK, "ytick.labelsize": TICK,
        "axes.spines.top": False, "axes.spines.right": False, "axes.titlelocation": "left",
        "axes.linewidth": 0.6, "xtick.direction": "out", "ytick.direction": "out",
        "xtick.major.width": 0.6, "ytick.major.width": 0.6, "xtick.minor.width": 0.52, "ytick.minor.width": 0.52,
        "legend.frameon": False, "pdf.fonttype": 42, "ps.fonttype": 42, "savefig.dpi": 400,
    })


def plain_log_ticks(ax):
    """On a logarithmic y-axis that spans less than 1.7 decades, label a few plain decimal ticks."""
    lo, hi = ax.get_ylim()
    ax.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    if hi / lo >= 50:
        return
    for mult in ((1, 1.5, 2, 3, 5, 7), (1, 2, 5), (1,)):
        ticks = [m * 10.0 ** k for k in range(-6, 2) for m in mult if lo <= m * 10.0 ** k <= hi]
        if len(ticks) <= 5:
            break
    ax.yaxis.set_major_locator(matplotlib.ticker.FixedLocator(ticks))
    ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f"{v:g}"))
    ax.yaxis.set_minor_locator(matplotlib.ticker.NullLocator())


def curve(ax, s, method, style_key=None):
    g = s[s["method"] == method].sort_values("T")
    if g.empty:
        return
    st = dict(STYLE[style_key or method])
    label = st.pop("label")
    ax.errorbar(g["T"], g["mean"], yerr=g["ci"].fillna(0), capsize=1.5, elinewidth=0.7, capthick=0.7,
                markeredgewidth=0, label=label, **st)


def bench_runs():
    """Final rows of the benchmark runs and of the runs with larger budgets."""
    import pandas as pd
    parts = [final_rows(df) for df in (load("bench"), load("large_budgets")) if df is not None]
    return pd.concat(parts, ignore_index=True)


def fig_bench():
    """Gap of the average plans against the budget on the three card games."""
    apply_style()
    s = summarize(bench_runs(), ["game", "T", "method"])
    s = s[s["n"] >= 3]
    fig, axes = plt.subplots(1, 3, figsize=(6.75, 2.1))
    titles = {"kuhn": "Kuhn poker", "leduc": "Leduc poker", "liars4": "Liar's dice"}
    for ax, game in zip(axes, ["kuhn", "leduc", "liars4"]):
        sg = s[s["game"] == game]
        # the card games pay at the end: the program's "da" is the terminal variant there
        for m in ["balanced", "ixomd", "adaptive"]:
            curve(ax, sg, m)
        curve(ax, sg, "da", "daterm")
        ax.set_title(titles[game])
        ax.set_xscale("log"); ax.set_yscale("log")
        ax.set_xlabel("episodes $T$")
        ax.margins(0.06)
        ax.xaxis.set_major_locator(matplotlib.ticker.LogLocator(base=10, numticks=6))
        ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
        plain_log_ticks(ax)
    axes[0].set_ylabel("Nash gap")
    handles, labels = axes[0].get_legend_handles_labels()
    order = [labels.index(STYLE[m]["label"]) for m in ["daterm", "adaptive", "ixomd", "balanced"]]
    fig.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper center", ncol=4,
               bbox_to_anchor=(0.53, 1.02), columnspacing=1.6, handlelength=2.2, handletextpad=0.5)
    fig.subplots_adjust(left=0.075, right=0.99, bottom=0.19, top=0.8, wspace=0.27)
    return fig


def fig_comb():
    """Continue-or-exit game: gap against the budget at H = 16, and the budget that reaches gap 1/16."""
    apply_style()
    from summarize import to_target
    fig, axes = plt.subplots(1, 2, figsize=(6.75, 2.2))
    methods = ["balanced", "ixomd", "adaptive", "da", "daterm"]
    ax = axes[0]
    comb = load("comb_budgets")
    if comb is not None:
        sc = summarize(final_rows(comb), ["T", "method"])
        for m in methods:
            curve(ax, sc, m)
    ax.axhline(0.0625, color="black", lw=0.5, ls=(0, (1, 1.5)))
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xlabel("episodes $T$"); ax.set_ylabel("Nash gap")
    ax.set_title("Gap at $H=16$ (dotted line: target $1/16$)")
    ax.xaxis.set_major_locator(matplotlib.ticker.LogLocator(base=10, numticks=6))
    ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    ax.margins(0.07)
    ax = axes[1]
    t = to_target("comb_search", 0.0625)
    if t is not None:
        for m in methods:
            g = t[(t["method"] == m) & t["reached"]].sort_values("H")
            st = dict(STYLE[m]); st.pop("label")
            ax.plot(g["H"], g["T"], markeredgewidth=0, **st)
        hs = np.array(sorted(t["H"].unique()), dtype=float)
        ax.set_xscale("log", base=2); ax.set_yscale("log")
        ax.set_xticks(hs); ax.set_xticklabels([str(int(h)) for h in hs])
        ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    ax.set_xlabel("stages $H$"); ax.set_ylabel("episodes")
    ax.set_title("Smallest budget with gap at most $1/16$")
    ax.margins(0.08)
    handles, labels = axes[0].get_legend_handles_labels()
    order = [labels.index(STYLE[m]["label"]) for m in ["daterm", "da", "adaptive", "ixomd", "balanced"] if STYLE[m]["label"] in labels]
    fig.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper center", ncol=5,
               bbox_to_anchor=(0.53, 1.02), columnspacing=1.4, handlelength=2.2, handletextpad=0.5)
    fig.subplots_adjust(left=0.075, right=0.99, bottom=0.18, top=0.8, wspace=0.22)
    return fig


def fig_profile():
    """Single-decision games: smallest budget that reaches gap 1/16, against the number of stages."""
    apply_style()
    from summarize import to_target
    fig, axes = plt.subplots(1, 2, figsize=(3.25, 2.0))
    panels = [("profile_rootrep", "early choice", 2.0), ("profile_late", "late choice", 1.0)]
    for ax, (name, title, power) in zip(axes, panels):
        t = to_target(name, 0.0625)
        ax.set_title(title)
        ax.set_xscale("log", base=2); ax.set_yscale("log")
        ax.set_xlabel("stages $H$")
        if t is None:
            continue
        # in these games DA-FTRL runs in its general form; it is drawn in the style of the main method
        for m, key in (("balanced", "balanced"), ("ixomd", "ixomd"), ("adaptive", "adaptive"), ("da", "daterm")):
            g = t[(t["method"] == m) & t["reached"]].sort_values("H")
            st = dict(STYLE[key]); st.pop("label")
            label = "DA-FTRL" if m == "da" else STYLE[key]["label"]
            ax.plot(g["H"], g["T"], markeredgewidth=0, label=label, **st)
        hs = np.array(sorted(t["H"].unique()), dtype=float)
        # lower bound of Theorem 3 at eps = 1/16 and delta = 0.05: Phi = H^2 (early) or H (late)
        ax.plot(hs, hs ** power * np.log(20) / (128 * 0.0625 ** 2), color="black", lw=0.8, ls=(0, (1, 1)), label="lower bound")
        ax.set_xticks(hs); ax.set_xticklabels([str(int(h)) for h in hs])
        ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
        ax.margins(0.07)
    axes[0].set_ylabel("episodes to gap $1/16$")
    lo = min(ax.get_ylim()[0] for ax in axes); hi = max(ax.get_ylim()[1] for ax in axes)
    for ax in axes:
        ax.set_ylim(lo, hi)
        ax.yaxis.set_major_locator(matplotlib.ticker.LogLocator(base=10, numticks=8))
        ax.yaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    axes[1].set_yticklabels([])
    handles, labels = axes[0].get_legend_handles_labels()
    order = [labels.index(x) for x in ["DA-FTRL", STYLE["adaptive"]["label"], STYLE["ixomd"]["label"], STYLE["balanced"]["label"], "lower bound"]]
    fig.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper center", ncol=2,
               bbox_to_anchor=(0.53, 1.02), columnspacing=1.0, handlelength=2.0, handletextpad=0.4, labelspacing=0.25)
    fig.subplots_adjust(left=0.165, right=0.985, bottom=0.185, top=0.66, wspace=0.08)
    return fig


def fig_time():
    """Gap of the average plans against the training time of the two players."""
    apply_style()
    runs = bench_runs()
    fig, axes = plt.subplots(1, 3, figsize=(6.75, 2.1))
    titles = {"kuhn": "Kuhn poker", "leduc": "Leduc poker", "liars4": "Liar's dice"}
    for ax, game in zip(axes, ["kuhn", "leduc", "liars4"]):
        rg = runs[runs["game"] == game]
        sg = summarize(rg, ["game", "T", "method"])
        st = summarize(rg, ["game", "T", "method"], value="train_sec").rename(columns={"mean": "sec"})
        sg = sg.merge(st[["T", "method", "sec"]], on=["T", "method"])
        sg = sg[sg["n"] >= 3]
        for m, key in (("balanced", "balanced"), ("ixomd", "ixomd"), ("adaptive", "adaptive"), ("da", "daterm")):
            g = sg[sg["method"] == m].sort_values("T")
            style = dict(STYLE[key]); label = style.pop("label")
            ax.errorbar(g["sec"], g["mean"], yerr=g["ci"].fillna(0), capsize=1.5, elinewidth=0.7, capthick=0.7,
                        markeredgewidth=0, label=label, **style)
        ax.set_title(titles[game])
        ax.set_xscale("log"); ax.set_yscale("log")
        ax.set_xlabel("training time (s)")
        ax.margins(0.06)
        ax.xaxis.set_major_locator(matplotlib.ticker.LogLocator(base=10, numticks=7))
        ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
        plain_log_ticks(ax)
    axes[0].set_ylabel("Nash gap")
    handles, labels = axes[0].get_legend_handles_labels()
    order = [labels.index(STYLE[m]["label"]) for m in ["daterm", "adaptive", "ixomd", "balanced"]]
    fig.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper center", ncol=4,
               bbox_to_anchor=(0.53, 1.02), columnspacing=1.6, handlelength=2.2, handletextpad=0.5)
    fig.subplots_adjust(left=0.075, right=0.99, bottom=0.19, top=0.8, wspace=0.27)
    return fig


def main():
    os.makedirs(FIGURES, exist_ok=True)
    for name, make in (("fig_bench", fig_bench), ("fig_comb", fig_comb), ("fig_profile", fig_profile), ("fig_time", fig_time)):
        fig = make()
        path = os.path.join(FIGURES, name + ".pdf")
        fig.savefig(path)
        plt.close(fig)
        print("wrote", os.path.relpath(path, os.path.join(FIGURES, "..")))


if __name__ == "__main__":
    main()
