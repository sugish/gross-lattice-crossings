# /// script
# requires-python = ">=3.10"
# dependencies = ["matplotlib==3.10.7"]
# ///
"""Rebuild the README figure with uv run examples/plot_first_crossings.py."""

import json

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from crossings import ROOT, counts, first_signs


def main():
    forms = json.loads((ROOT / "orders.json").read_text(encoding="utf-8"))["59"]
    left, right = (counts(59, forms[i - 1]).primitive for i in (5, 6))
    pos, gain, neg, loss = first_signs(left, right)
    norms = range(1, max(pos, neg) + 1)
    delta = [left[n] - right[n] for n in norms]

    ink, muted = "#1c2b38", "#506373"
    positive, negative = "#08665d", "#a34218"
    fig, ax = plt.subplots(figsize=(7.3, 2.9))
    fig.subplots_adjust(left=0.12, right=0.98, bottom=0.23, top=0.81)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#d5dce0", linewidth=0.6, linestyle=(0, (2, 4)))
    ax.axhline(0, color="#8b99a2", linewidth=1)
    ax.bar(norms, delta, width=0.65,
           color=[positive if d > 0 else negative for d in delta], zorder=2)
    ties = [n for n, d in zip(norms, delta) if d == 0]
    ax.scatter(ties, [0] * len(ties), s=17, color=muted, zorder=3)

    first = min(pos, neg)
    ax.annotate(f"Equal counts through $n={first-1}$", (first / 2, 0),
                xytext=(0, 9), textcoords="offset points", ha="center",
                color=muted, fontsize=12)
    for n, value, color, offset, align in (
        (pos, gain, positive, 5, "bottom"), (neg, loss, negative, -5, "top")
    ):
        ax.annotate(f"${value:+d}$ at $n={n}$", (n + 0.34, value),
                    xytext=(0, offset), textcoords="offset points", ha="right",
                    va=align, color=color, fontsize=13)

    ax.set_title(r"Primitive counts at $p=59$ (type 5 minus type 6)", loc="left",
                 fontsize=15, color=ink, pad=6)
    ax.set_ylabel(r"$\Delta(n)$", fontsize=14, color=ink, labelpad=4)
    ax.set_xlabel(r"Norm $n$", fontsize=13, color=ink, labelpad=4)
    ax.set_xlim(0.5, max(norms) + 0.55)
    ax.set_ylim(loss - 0.95, gain + 0.95)
    ax.set_xticks([1, 5, 10, first - 1, pos, neg])
    ax.set_yticks([loss, 0, gain], [f"−{abs(loss)}", "0", f"+{gain}"])
    ax.tick_params(axis="both", length=0, labelsize=11, colors=muted)
    for spine in ax.spines.values():
        spine.set_visible(False)

    path = ROOT.parent / "figures" / "first-crossings-p59.png"
    path.parent.mkdir(exist_ok=True)
    fig.savefig(path, dpi=180, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
