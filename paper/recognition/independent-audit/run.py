"""Recompute the short-axis table and all finite-prime data with Python 3.10+.

From the repository root, run python paper/recognition/independent-audit/run.py.
Generated CSVs stay in independent-audit/generated/. The last steps compare
the outputs with the manuscript data and the published independent-audit data.
"""

import csv
import gzip
import hashlib
import subprocess
import sys

from audit_paths import AUDIT, GENERATED


EXPECTED_PAIR_DIGEST = "bda2fc6bbd1f229798cf5bef32755d4b1daa28540fe7ad62d59de924e10a3c0e"


def csv_digest(path):
    """Digest the CSV bytes as produced by csv.writer, ignoring gzip encoding."""
    digest = hashlib.sha256()
    lines = 0
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as stream:
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
            lines += chunk.count(b"\n")
    return digest.hexdigest(), lines - 1


def check_archived_outputs():
    results = AUDIT / "results"
    for generated, archived, expected_rows in (
        ("finite_all_pairs.csv.gz", "all-pairs.csv.gz", 3_114_181),
        ("finite_signatures.csv", "type-signatures.csv.gz", 50_682),
    ):
        digest, rows = csv_digest(GENERATED / generated)
        if rows != expected_rows or (digest, rows) != csv_digest(results / archived):
            raise ValueError(f"Recomputed {generated} disagrees with results/{archived}")
        if archived == "all-pairs.csv.gz" and digest != EXPECTED_PAIR_DIGEST:
            raise ValueError(f"Unexpected SHA-256 for the uncompressed pair table: {digest}")
        print(f"results/{archived}: {rows:,} rows; uncompressed SHA-256 {digest}")
    with ((GENERATED / "finite_pairs.csv").open(encoding="ascii", newline="") as new,
          (results / "prime-summary.csv").open(encoding="ascii", newline="") as archived):
        if list(csv.reader(new)) != list(csv.reader(archived)):
            raise ValueError("Recomputed per-prime summary differs from results/prime-summary.csv")
    print("All per-prime summary fields match results/prime-summary.csv.")


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("This audit requires Python 3.10 or newer.")
    GENERATED.mkdir(exist_ok=True)
    for command in (
        ["independent_table.py"],
        ["finite_forms.py"],
        ["finite_graph_types.py"],
        ["finite_type_counts.py", "--check-points"],
        ["finite_signatures.py"],
        ["finite_pairs.py", "--all-pairs", str(GENERATED / "finite_all_pairs.csv.gz")],
        ["finite_compare_reference.py"],
    ):
        print("Running", *command, flush=True)
        subprocess.run([sys.executable, *command], cwd=AUDIT, check=True)
    check_archived_outputs()


if __name__ == "__main__":
    main()
