#!/usr/bin/env python3
"""Repack the Gross lattice proofs for Lean 4.35, using only the standard library.

Run python -B law_grid.py PATH_TO_LEAN --output PATH_TO_OUTPUT from a checkout
with the original GrossCrossings tree. The input directory contains lakefile.toml.
Compile the generated modules in alphabetical order in the same Lean environment
as the other LowerLaw modules. Use --check to verify the sources in place.
The reference manifest next to this script covers the input sources after
normalizing UTF-8 BOMs and line endings. The program never overwrites a
generated file whose contents have changed.
"""
import argparse
import hashlib
from pathlib import Path
import re

TARGETS = ("LawAxisGap", "GrossLimits", "GrossTypeMaximum", "LawGrossGap")
SIZES = (50, 83, 100, 121)
# Put the mutually private lemmas in distinct modules.
BOUNDARIES = (14, 29, 50, 73, 83, 94, 100, 121)
IMPORT = re.compile(r"^import (\S+)\s*$", re.MULTILINE)


def read_sources(root):
    sources = {}

    def visit(mod):
        if mod in sources or mod == "Mathlib" or mod.startswith("Mathlib."):
            return
        if not mod.startswith("GrossCrossings."):
            raise ValueError(f"Unexpected dependency {mod}")
        filename = (root / Path(*mod.split("."))).with_suffix(".lean")
        text = filename.read_text(encoding="utf-8-sig")
        for imp in IMPORT.findall(text):
            visit(imp)
        sources[mod] = text

    for target, size in zip(TARGETS, SIZES):
        visit("GrossCrossings.Directional." + target)
        if len(sources) != size:
            raise ValueError(f"Expected {size} files through {target}, got {len(sources)}")
    return sources


def port(mod, text):
    """Local proof adaptations for Lean 4.35."""
    if mod == "GrossCrossings.Directional.SmallAxisMatch":
        # norm_num now closes all four integer primality goals.
        old = "(by norm_num; decide)"
        if text.count(old) != 4:
            raise ValueError(f"Review primality proofs in {mod}")
        text = text.replace(old, "(by norm_num)")
    elif mod == "GrossCrossings.Directional.GrossSubring":
        # Rewriting preservation of zero and addition now closes both goals.
        for proof in ("rw [hz,Matrix.mulVec_zero,map_zero]", "rw [h,Matrix.mulVec_add,map_add]"):
            text = text.replace(proof + "\n    rfl", proof)
    elif mod == "GrossCrossings.Directional.GrossLatticeBridge":
        # Quaternion simplification now handles -0 as well.
        proof = "apply Quaternion.ext <;> simp [gross]"
        text = text.replace(proof + "\n    exact neg_zero", proof)
    elif mod in ("GrossCrossings.Directional.AxisThirtyOne",
                 "GrossCrossings.Directional.AxisTwentyThree"):
        # Avoid the <m token when importing all of Mathlib.
        text = text.replace("show 0<m ∧", "show 0 < m ∧")
    elif mod in ("GrossCrossings.Directional.PairConjugacy",
                 "GrossCrossings.Directional.PairConjugacySubring"):
        # The elaborating rewrites now discharge reflexive equalities.
        text = text.replace("Quaternion.coe_commutes]\n    rfl", "Quaternion.coe_commutes]")
        text = text.replace("Quaternion.coe_commutes]\n  rfl", "Quaternion.coe_commutes]")
        text = text.replace("neg_neg, mul_assoc]\n  rfl", "neg_neg, mul_assoc]")
        text = text.replace("erw [he, neg_mul, hsx]; rfl", "erw [he, neg_mul, hsx]")
    elif mod in ("GrossCrossings.Directional.SharpAxis11",
                 "GrossCrossings.Directional.SharpAxis20"):
        text = text.replace("by norm_num; decide", "by norm_num")
    elif mod == "GrossCrossings.Directional.GrossRationalConjugacy":
        text = text.replace("sub_eq_add_neg,add_comm]\n    rfl", "sub_eq_add_neg,add_comm]")
    elif mod == "GrossCrossings.Directional.OrderGamma":
        # simp has already distributed star across addition.
        text = text.replace(
            "exact (congrArg (fun z : H => ((r : ℝ) : H) * z) (star_add x.val y.val)).trans"
            "\n      (mul_add _ _ _)",
            "exact mul_add _ _ _",
        )
    return text


def generate(sources):
    with_header = []
    for mod, text in sources.items():
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        with_header.append(f"{digest}  {mod.replace('.', '/')}.lean\n")
    data = "".join(with_header)
    manifest = Path(__file__).with_name("law-grid-sources.sha256")
    if manifest.read_text(encoding="utf-8") != data:
        raise ValueError(f"Gross source snapshot does not match {manifest}")
    yield manifest.name, data
    owners = {}
    start = 0
    for idx, stop in enumerate(BOUNDARIES):
        name = "LawGrid" + chr(ord("A") + idx)
        imports = ["Mathlib"]
        bodies = []
        for mod in list(sources)[start:stop]:
            text = sources[mod]
            for imp in IMPORT.findall(text):
                if imp.startswith("GrossCrossings."):
                    dep = owners[imp]
                    if dep != name and dep not in imports:
                        imports.append(dep)
            owners[mod] = name
            body = port(mod, IMPORT.sub("", text)).strip()
            opens = len(re.findall(r"^(?:(?:noncomputable )?section(?: |$)|namespace )",
                                   body, re.M))
            closes = len(re.findall(r"^end(?: |$)", body, re.M))
            if opens != closes:
                raise ValueError(f"Scope mismatch in {mod}")
            bodies.append(f"-- Source {mod.replace('.', '/')}.lean\nsection\n{body}\nend\n")
        header = "".join(f"import {imp}\n" for imp in imports)
        header += "\n-- Generated by law_grid.py. Sections preserve source boundaries.\n"
        header += "set_option maxHeartbeats 2000000\n\n"
        yield name + ".lean", header + "\n".join(bodies)
        start = stop


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--output", type=Path, default=Path.cwd())
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.check:
        args.output.mkdir(parents=True, exist_ok=True)
    for filename, text in generate(read_sources(args.root)):
        dest = args.output / filename
        if dest.exists():
            if dest.read_text(encoding="utf-8") != text:
                raise ValueError(f"Source differs: {dest}. Keep or move it before regenerating.")
        elif args.check:
            raise ValueError(f"Missing {dest}")
        else:
            with dest.open("x", encoding="utf-8", newline="\n") as out:
                out.write(text)
        print(f"{filename}: {text.count(chr(10))} lines")


if __name__ == "__main__":
    main()
