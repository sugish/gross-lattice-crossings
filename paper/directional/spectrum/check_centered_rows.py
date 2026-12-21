"""Check every short-axis score against the 247 rows of LawRows.lean.

Run python -B -O paper/directional/spectrum/check_centered_rows.py [LawRows.lean]
from the repository root. This integer check needs only Python 3.10+.

The label box comes from LawShortLabels.fits. We scan it directly rather
than generating restricted bands as in LawLabelEnum.enumerate. Primitive
directions are recovered layer by layer from a discriminant equation.
No other script, orbit reduction, or saved profile data is used.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import re


UNITS = tuple(a for a in range(24) if gcd(a, 24) == 1)
DEFAULT_TABLE = Path(__file__).resolve().parents[3] / "tail-lean" / "LawRows.lean"


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def read_table(path):
    """Read the literal lists and check that the dispatcher uses all of them."""
    text = path.read_text(encoding="utf-8-sig")
    dispatch = text.split("def rows : ℕ → List Row", 1)[1].split("end LowerLaw.Table")[0]
    require(dispatch.split() == (" ".join(f"| {a} => rows{a}" for a in UNITS)
                                  + " | _ => []").split(), "dispatcher")
    chunks = re.findall(r"def rows(\d+) : List Row := \[(.*?)\]\s*(?=def rows)", text, re.S)
    require(tuple(int(a) for a, _ in chunks) == UNITS, "table lists")
    table = defaultdict(list)
    for a, body in chunks:
        for entry in body.strip().splitlines():
            found = re.fullmatch(
                r"\s*⟨(\d+),\s*(\d+),\s*(\d+),\s*\[([\d, ]*)\],\s*\[([\d, ]*)\]⟩,?",
                entry,
            )
            require(found is not None, "unexpected row", a, entry)
            d, num, den = map(int, found.groups()[:3])
            pos, neg = (tuple(map(int, group.split(","))) if group else ()
                        for group in found.groups()[3:])
            require(3 <= d < 300 and num > 0 and den > 0, "row shape", a, entry)
            for q in pos + neg:
                require(5 <= q and d % q == 0 and
                        all(q % k for k in range(2, isqrt(q)+1)), "prime factor", q, d)
            table[int(a), d].append((num, den, pos, neg))
    require(sum(map(len, table.values())) == 247, "row count")
    return table


def directions(d, k, w, b):
    """4*k*m = d*x^2 + (2*k*y-w*x)^2 gives all primitive directions."""
    for m in range(1, (d-1)//8 + 1):
        bound = isqrt(4*k*m // d)
        for x in range(-bound, bound+1):
            delta = 4*k*m - d*x*x
            root = isqrt(delta)
            if root*root != delta:
                continue
            for t in {root, -root}:
                y, rem = divmod(t+w*x, 2*k)
                if rem == 0 and gcd(x, y) == 1:
                    require(b*x*x-w*x*y+k*y*y == m, "direction", d, k, w, b, m, x, y)
                    yield m, x, y


def profiles(counts):
    """One bit per (layer, residue), with residue changing fastest."""
    groups = defaultdict(list)
    for k, w, b in product(range(1, 10), range(10), range(1, 76)):
        d = 4*k*b - w*w
        if not (3 <= d < 300 and w <= k <= b):
            continue
        moves = tuple(directions(d, k, w, b))
        for v, u in product(range(-13, 10), range(-79, 5)):
            s, t = w*u-2*b*v, w*v-2*k*u
            if not (0 <= 2*t <= d and 4*s*s <= d*d):
                continue
            counts["centered_labels"] += 1
            r = (w*u*v-k*u*u-b*v*v) % d
            if gcd(r, d) != 1:
                continue
            counts["unit_labels"] += 1
            mask = 0
            for m, x, y in moves:
                mask |= 1 << (m*d + (s*x+t*y) % d)
            groups[d, r].append(mask)
    require(counts["centered_labels"] == 59767, "centered labels", counts)
    return groups


def score(d, masks):
    """The least set bit gives the first missing layer of an ordered pair."""
    best = 0
    for left, right in product(masks, repeat=2):
        difference = left & ~right
        if difference:
            bit = (difference & -difference).bit_length() - 1
            best = max(best, bit // d)
    return best


def compare(path):
    table = read_table(path)
    squares = {q: {z*z % q for z in range(q)}
               for rows in table.values() for _, _, pos, neg in rows for q in pos+neg}
    counts = Counter()
    groups = profiles(counts)
    used = set()
    for d in range(3, 300):
        for r in range(d):
            if gcd(d, r) != 1:
                continue
            masks = groups.get((d, r), ())
            m = score(d, masks)
            counts["unit_rows"] += 1
            counts["ordered_pairs_including_self"] += len(masks)**2
            counts["above_sixth"] += 24*m > d
            counts["at_sixth"] += 24*m == d
            for a in UNITS:
                if (a-r) % gcd(24, d):
                    continue
                counts["compatible_triples"] += 1
                hits = 0
                for i, (num, den, pos, neg) in enumerate(table.get((a, d), ())):
                    if not (all((-6*r) % q in squares[q] for q in pos)
                            and all((-6*r) % q not in squares[q] for q in neg)):
                        continue
                    require(num*(24*m-d) == den*d, "threshold", d, a, r, m, num, den)
                    hits += 1
                    used.add((a, d, i))
                require(bool(hits) == (24*m > d), "existence", d, a, r, m, hits)
                counts["active_triples"] += bool(hits)
                counts["threshold_checks"] += hits
    counts["table_rows_used"] = len(used)
    require(len(used) == 247, "unreached rows", len(used))
    return counts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, default=DEFAULT_TABLE)
    for key, value in compare(parser.parse_args().table).items():
        print(key, value)
