"""Replay the residue support table in slope-fibres.md. Python 3.9+.

The adjacent spectrum directory supplies check_law.py, check_spectrum.py,
check_weights.py and atoms.csv. No generated spectrum.csv is required.
"""

import argparse
import csv
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent


def require(condition, *reason):
    if not condition:
        raise ArithmeticError(reason)


def stored_table():
    """Read the actual Markdown rows, including their claimed lower bounds."""
    note = (HERE / "slope-fibres.md").read_text(encoding="utf-8")
    rows = note.split("<!-- fibres:start -->")[1].split("<!-- fibres:end -->")[0]
    result = {}
    for row in rows.splitlines():
        if not row.startswith("| ") or not row[2].isdigit():
            continue
        raw, values, bound = (s.strip() for s in row.strip("|").split("|"))
        alphas = tuple(map(int, raw.split(",")))
        odd = any(a % 4 == 3 for a in alphas)
        require(bound == ("$D_0$" if odd else "$29D_0/8$"), "bound", row)
        for value in values.split(","):
            slope = Q(value)
            require(slope not in result, "duplicate slope", slope)
            result[slope] = alphas
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spectrum", type=Path, default=HERE.parent / "spectrum")
    src = parser.parse_args().spectrum.resolve()
    sys.path.insert(0, str(src))
    from check_law import UNITS, short_events, long_events
    from check_weights import avoid

    short = [e for e in short_events() if e[0] <= 20]
    long = list(long_events(20))
    events = defaultdict(lambda: defaultdict(set))
    for x, a, signs, d in short + long:
        require(0 < x <= 20 and a in UNITS and 3 <= d <= 720, "event", x, a, d)
        events[a][x].add(signs)
    require((len(short), len(long)) == (219, 76), "event counts")

    # avoid returns the conditional probability among all sign assignments.
    # Tie all events at the same x before taking the difference.
    mass = defaultdict(dict)
    residual = {}
    for a in UNITS:
        before, excluded = Q(1), set()
        for x, tests in sorted(events[a].items()):
            excluded.update(tests)
            after = avoid(frozenset(excluded))
            require(0 <= after <= before, "monotonicity", a, x)
            if after < before:
                mass[(x+1)/(6*x)][a] = (before-after)/8
            before = after
        if before:
            residual[a] = before/8
    require(residual == {1: Q(3, 2**28)}, "residual", residual)

    reference = {}
    with (src / "atoms.csv").open(encoding="utf-8-sig", newline="") as source:
        for row in csv.DictReader(source):
            x, slope = Q(row["x"]), Q(row["slope"])
            require((x+1)/(6*x) == slope and slope not in reference, "CSV", row)
            reference[slope] = Q(row["mass"])
    require(len(reference) == 39 and sum(reference.values()) + sum(residual.values()) == 1,
            "CSV total")
    require({s: sum(c.values()) for s, c in mass.items()} == reference, "atom masses")
    require({s: tuple(sorted(c)) for s, c in mass.items()} == stored_table(), "support table")

    first = {s for s, c in mass.items() if any(a % 4 == 3 for a in c)}
    other_mass = 1 - sum(reference[s] for s in first)
    pairs = sum(len(c) for c in mass.values())
    require((len(first), pairs, other_mass) == (23, 119, Q(281, 2**19)), "summary")
    print("219 short + 76 long events, 39 slope masses verified")
    print(f"{pairs} positive residue-slope pairs, {len(first)} + {len(mass)-len(first)} slopes")
    print("counts in residue order:", *(sum(a in c for c in mass.values()) for a in UNITS))
    print(f"residual at 1 mod 24: {residual[1]}, second group including tail: {other_mass}")


if __name__ == "__main__":
    main()
