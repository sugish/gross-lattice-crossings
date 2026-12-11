"""Final comparison only: reconstruct the submitted certificate's primitive
prefixes after the independent signatures have been written to disk.
Also compare the graph and curve counts individually at every prime.
"""

import csv
import hashlib
from itertools import groupby
from runpy import run_path

from audit_paths import GENERATED, PAPER


REFERENCE_HASH = "8a127cc0ec9265d5a49a736b6b4f99cf7a98e04b0f86fa1ba8d89feba5348ca6"


def prime_counts(name, field):
    with (GENERATED / name).open(encoding="ascii", newline="") as f:
        return {int(r["p"]): int(r[field]) for r in csv.DictReader(f)}


def as_bits(norms):
    return sum(1 << int(norm) for norm in norms.split())


def compare(reference):
    counts = prime_counts("finite_type_counts.csv", "types")
    graph_counts = prime_counts("finite_graph_types.csv", "parity_invariants")
    if graph_counts != counts:
        raise ValueError("Graph invariants and curve orbit counts differ")
    visited = set()
    with (GENERATED / "finite_signatures.csv").open(encoding="ascii", newline="") as f:
        for p, rows in groupby(csv.DictReader(f), lambda r: int(r["p"])):
            independent = {as_bits(r["primitive_norms"]) for r in rows}
            if p in visited or len(independent) != counts[p]:
                raise ValueError(f"Type count differs or rows repeated at {p}")
            visited.add(p)
            # In these two characteristics the submitted code returns a single
            # type without computing a spectrum. Its cutoff is below norm 3.
            if p in (2, 3):
                if independent != {0}:
                    raise ValueError(f"Unexpected short norm at {p}")
                continue
            bound = (4*p + 4)//15
            original = {reference["shell_bits"](p, m, bound)
                        for m in reference["even_matrices"](p)}
            if original != independent:
                raise ValueError(f"Type-by-type primitive prefix mismatch at {p}")
    if visited != counts.keys():
        raise ValueError("The prime lists differ")
    print(f"Curve counts = parity-invariant counts = distinct signatures at all {len(visited)} primes.")
    print(f"All {sum(counts[p] for p in visited if p > 3)} prefixes at p >= 5 match "
          "the reference before pair aggregation; p=2,3 have one type and empty prefixes.")


if __name__ == "__main__":
    source = PAPER / "verify.py"
    code = source.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(code).hexdigest() != REFERENCE_HASH:
        raise ValueError("The checked-out verify.py differs from the audited version")
    compare(run_path(str(source)))
