"""Check the public inputs and optionally match them to the submitted TeX."""

import argparse
from hashlib import sha256
from pathlib import Path


PUBLIC = Path(__file__).resolve().parents[1]
HASHES = {
    "sharp-recognition.tex": "2b12e3d21d9a2e6de4bb7582f3ae887d078cccdc093a0eb48e840de17c25f07b",
    "verify.py": "8a127cc0ec9265d5a49a736b6b4f99cf7a98e04b0f86fa1ba8d89feba5348ca6",
    "primes.csv": "e5f6ff31605b945312c580ec7c4f0c0e25fbe0e959674d07675e5051bbd6462e",
}
SUBMITTED_TEX = "7ba048452484b3f93c1154e2c6b0b37a46b8db8b6c877e4e112bb602a1b0e650"
# Inclusive public line numbers and the offset to the submitted line numbers.
SECTIONS = [
    ("Recognition theorem and modular-curve comparison", 35, 87, 3),
    ("Proposition 2.1, definitions and proof", 120, 189, 3),
    ("Lemma 3.1 and proof", 229, 322, 3),
    ("Section 4", 324, 452, 3),
    ("Section 5 including Table 1", 453, 617, 3),
    ("Section 6 opening", 618, 626, 3),
    ("Section 6 after authorship statement", 627, 723, 5),
]


def read_verified(path, expected):
    source = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != expected:
        raise ValueError(f"Unrecognized file version: {path.name}")
    return source.splitlines()


def main(submitted):
    public = {name: read_verified(PUBLIC / name, digest) for name, digest in HASHES.items()}
    print("Public TeX, verify.py and primes.csv match the recorded versions.")
    if submitted:
        other = read_verified(submitted, SUBMITTED_TEX)
        for label, first, last, offset in SECTIONS:
            if public["sharp-recognition.tex"][first-1:last] != other[first+offset-1:last+offset]:
                raise ValueError(f"Different text in {label}")
            print(f"{label}: public {first}-{last} = submitted {first+offset}-{last+offset}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("submitted", nargs="?", type=Path, help="optional local copy of the submitted TeX")
    main(cli.parse_args().submitted)
