"""Build the prescribed-model theorem with the pinned Tau Ceti checkout.

Use a fresh output directory. All original sources stay untouched.
"""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "lean"
TAU = "234714a1a489a8e5fb9e014c0882eb7973da31ee"
MATHLIB = "3b556f815b813d7d43e156c4ffc2c07abb413ce0"
FINAL = ("SameRamification", "ArbitraryModel", "PureCommutators", "RescalePure",
         "LocalTensor", "Intrinsic", "AuditGlobal")


def check_rev(repo, expected):
    actual = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    if actual != expected:
        raise ValueError(f"{repo}: expected {expected}, got {actual}")


def prepare(out):
    changes = json.loads((HERE / "compatibility.json").read_text(encoding="utf-8"))
    deps = {}
    used = set()

    def visit(name):
        if name in deps:
            return
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name):
            raise ValueError(name)
        rel = name.replace(".", "/") + ".lean"
        inp = (HERE if name in FINAL else SOURCE) / rel
        src = inp.read_text(encoding="utf-8")
        if rel in changes:
            used.add(rel)
            lines = src.splitlines(keepends=True)
            for line, old, new in reversed(changes[rel]):
                i = line - 1
                j = i + len(old.splitlines())
                if "".join(lines[i:j]) != old:
                    raise ValueError(f"unexpected source: {rel}:{line}")
                lines[i:j] = new.splitlines(keepends=True)
            src = "".join(lines)
        dest = out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(src, encoding="utf-8")
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)", src, re.M)
        local = {k for k in imports if k in FINAL or k.startswith("GrossCrossings.")}
        for k in sorted(local):
            visit(k)
        deps[name] = local

    visit("AuditGlobal")
    if used != set(changes) or len(deps) != 138 + len(FINAL):
        raise ValueError("unexpected local import closure")
    print(f"{len(deps)} modules, {len(used)} adapted for Lean 4.38", flush=True)
    return deps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tau", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--kernel", action="store_true",
                        help="also replay proof dependencies into a fresh kernel")
    args = parser.parse_args()
    tau = args.tau.resolve()
    out = args.out.resolve()
    check_rev(tau, TAU)
    packages = tau / ".lake/packages"
    check_rev(packages / "mathlib", MATHLIB)
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.38.0-rc2," not in version:
        raise ValueError(version)
    out.mkdir(parents=True, exist_ok=False)
    pending = prepare(out)
    roots = [out, tau / ".lake/build/lib/lean"]
    roots.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))

    def build(name):
        path = out / name.replace(".", "/")
        log = path.with_suffix(".log")
        cmd = ["lean", "-j", "2", "-R", str(out)]
        if name in FINAL:
            cmd.append("-DwarningAsError=true")
        cmd.extend(["-o", str(path.with_suffix(".olean")), str(path.with_suffix(".lean"))])
        with log.open("wb") as stream:
            result = subprocess.run(cmd, cwd=out, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT)
        if result.returncode or name == "AuditGlobal":
            print(log.read_text(encoding="utf-8", errors="replace"), flush=True)
        result.check_returncode()
        return name

    done, running = set(), set()
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for name in list(pending):
                if len(running) == args.jobs:
                    break
                if pending[name] <= done:
                    running.add(pool.submit(build, name))
                    del pending[name]
            if not running:
                raise ValueError("no ready module")
            ready, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for fut in ready:
                done.add(fut.result())
            if len(done) % 10 == 0:
                print("built", len(done), flush=True)
    print("verified", len(done), "modules and 13 audited results", flush=True)
    if args.kernel:
        subprocess.run(["lean", "-j", "2", "--run", str(HERE / "KernelGlobal.lean")],
                       cwd=out, env=env, check=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
