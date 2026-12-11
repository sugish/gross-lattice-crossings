"""Locations in the checkout shared by the standalone audit programs."""

from pathlib import Path


if not __debug__:
    raise SystemExit("Run the audit with assertions enabled (no -O or PYTHONOPTIMIZE).")

AUDIT = Path(__file__).resolve().parent
PAPER = AUDIT.parent
GENERATED = AUDIT / "generated"
