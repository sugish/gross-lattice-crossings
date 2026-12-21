"""Rebuild the Lean 4.35 proof in a new directory. No downloads, Python 3.10+."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from collections import Counter
import law_grid
import law_grid_rows
import law_grid_extra
import law_grid_ramified
import make_orbit_data

HERE = Path(__file__).resolve().parent
AUDITS = [('FinalAudit', 'KernelCheck', 39), ('LawAudit', 'LawKernel', 67),
          ('LawResultAudit', 'LawKernel', 24), ('LawRamifiedAudit', 'LawKernel', 14)]
GROUPS = {'PIA1':16, 'PIA2':27, 'PIA3':39, 'PIZero':48, 'PIBase':49,
          'PIB1':55, 'PIB2':59, 'PIB3':65, 'PIB4':71, 'PIC1':78, 'PIC2':84, 'PIClosed':87}

def read(path):
    return path.read_text(encoding="utf-8-sig")

def checked(text, expected, filename):
    if sha256(text.encode()).hexdigest() != expected:
        raise ValueError(f"SHA256 mismatch for {filename}")
    return text

def primitive_formulas(root, hashes):
    files = {f: checked(read(root/f), digest, f) for f, digest in hashes.items()}
    groups, which = {}, {}
    start = 0
    for name, end in GROUPS.items():
        groups[name] = list(files)[start:end]
        start = end
        for f in groups[name]:
            which[f[:-5].replace('/', '.')] = name
    for name, members in groups.items():
        if name == 'PIBase':
            yield name + '.lean', files[members[0]]
            continue
        imports = ['import Mathlib']
        body = ['', '-- Local port of the Alpöge archive, 40e56bab. Original file boundaries are marked below.',
                'set_option autoImplicit false', 'set_option relaxedAutoImplicit false',
                'set_option maxSynthPendingDepth 3', 'set_option maxHeartbeats 4000000', '']
        for f in members:
            body.extend(['-- Source ' + f, 'section'])
            depth = 0
            for line in files[f].splitlines():
                m = re.match(r'^import (\S+)', line)
                if m:
                    mod = m[1]
                    if not mod.startswith('Mathlib') and which[mod] != name:
                        item = 'import ' + which[mod]
                        if item not in imports:
                            imports.append(item)
                    continue
                if re.match(r'^(noncomputable )?section( |$)|^namespace ',line):
                    depth += 1
                if re.match(r'^end( |$)',line):
                    depth -= 1
                body.append(line)
            if depth not in (0,1):
                raise ValueError(f"scope imbalance in {f}")
            body.extend(['end'] * (1 + depth) + [''])
        text = '\n'.join(imports + body) + '\n'
        if name in ('PIA2','PIC1'):
            text = text.replace('Finset.prod_le_prod ', 'Finset.prod_le_prod₀ ')
        if name == 'PIB3':
            for tag in ['hld','h1']:
                text = text.replace('rw ['+tag+', logDeriv_mul','erw ['+tag+', logDeriv_mul')
        if name == 'PIC1':
            text = text.replace('  rw [logDeriv_mul (f := fun z => ∏', '  erw [logDeriv_mul (f := fun z => ∏')
            text = text.replace('  rw [h6]\n  refine Finset.sum_congr',
                                '  rw [Finset.prod_fn] at h6\n  rw [h6]\n  refine Finset.sum_congr')
        yield name + '.lean', text

def audit_targets(out, audit, count):
    text = read(out/(audit+'.lean'))
    targets = re.findall(r'^#check (\S+)$', text, flags=re.M)
    if len(targets) != count or len(set(targets)) != count:
        raise ValueError(f'expected {count} distinct targets in {audit}')
    body = text.partition('for name in #[')[2].partition('] do')[0]
    if [s.strip() for s in body.split(',')] != ['``'+name for name in targets]:
        raise ValueError(f'axiom audit and #check targets disagree in {audit}')
    return targets

def prepare(args, out):
    port = json.loads(read(HERE/'port.json'))
    generated = dict(primitive_formulas(args.rh/'src', port['pi']))
    sources = HERE.parent/'lean'
    lattice = law_grid.read_sources(sources)
    for stream in [law_grid.generate(lattice), law_grid_rows.extra(sources, lattice)]:
        generated.update((n, text) for n, text in stream if n.endswith('.lean'))
    generated['OrbitData.lean'] = make_orbit_data.generate(Counter()).decode('utf-8')
    for f, digest in port['zeta'].items():
        original = checked(read(args.zeta/f), digest, f)
        lines = original.splitlines(True)
        for i, j, replacement in reversed(port['edits'].get(f, [])):
            lines[i:j] = replacement
        generated[f] = ''.join(lines)
    order = []
    for record in read(HERE/'sources.sha256').splitlines():
        digest, f = record.split('  ')
        if f == 'LawGridL.lean':
            with (out/'law-grid-k.sha256').open('x', encoding='utf8', newline='\n') as target:
                target.write(read(HERE/'law-grid-k.sha256'))
            generated.update((n, text) for n, text in law_grid_ramified.generate(sources, out)
                             if n.endswith('.lean'))
        if f == 'LawGridK.lean':
            # This generator verifies the contents of the first ten bundles.
            for name in ['law-grid-sources.sha256','law-grid-i.sha256','law-grid-j.sha256']:
                with (out/name).open('x', encoding='utf8', newline='\n') as target:
                    target.write(read(HERE/name))
            generated.update((n, text) for n, text in law_grid_extra.generate(sources, out, None)
                             if n.endswith('.lean'))
        if f in generated:
            text = generated.pop(f)
        elif f.startswith('GrossCrossings/'):
            text = read(HERE.parent/'lean'/f)
        else:
            text = read(HERE/f)
        checked(text, digest, f)
        dest = out/f
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open('x', encoding='utf8', newline='\n') as target:
            target.write(text)
        order.append(f)
    if generated or len(set(order)) != len(order):
        raise ValueError("unexpected inventory")
    for audit, _, count in AUDITS:
        if audit+'.lean' not in order:
            raise ValueError(f'missing audit {audit}')
        audit_targets(out, audit, count)
    print(f"Verified {len(order)} Lean sources (UTF-8, LF)", flush=True)
    return order

def build(args, out, order):
    compact = args.compact.resolve()
    if not (compact/'.lake/build/lib/lean/Main.olean').is_file():
        raise ValueError('build grh-compact first')
    meta = json.loads(read(compact/'lake-manifest.json'))
    packages = [compact/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in meta['packages']]
    libs = [p.resolve() for p in args.compiled] + [out, compact/'.lake/build/lib/lean'] + packages
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)))
    lean = str(args.lean.resolve()) if args.lean else 'lean'
    def call(commands):
        subprocess.run([lean]+commands, cwd=out, env=env, check=True)
    version = subprocess.check_output([lean,'--version'], cwd=out, env=env, text=True)
    if '4.35.0' not in version or 'eb6cafb7' not in version:
        raise ValueError(version)
    for f in order:
        if args.compiled and f not in {name+'.lean' for name, _, _ in AUDITS}:
            continue
        extra = ['-DrelaxedAutoImplicit=false'] if f.startswith('Zeta23/') else []
        print('Checking',f,flush=True)
        call(extra + ['-R','.', '-o', f[:-5]+'.olean', f])
    if args.kernel:
        for audit, driver, count in AUDITS:
            targets = audit_targets(out, audit, count)
            call(['-s65536','--run', str(HERE/(driver+'.lean')), *targets])

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rh', required=True, type=Path, help='riemann-hypothesis checkout containing src/')
    parser.add_argument('--zeta', required=True, type=Path, help='zeta23 directory containing Zeta23/')
    parser.add_argument('--compact', type=Path, help='built grh-compact')
    parser.add_argument('--lean', type=Path, help='path to lean 4.35.0 executable')
    parser.add_argument('--out', type=Path, help='new, not yet existing directory')
    parser.add_argument('--prepare', action='store_true',help='stop after checking and staging sources')
    parser.add_argument('--compiled', action='append', default=[], type=Path,
                        help='reuse a local Lean library, skip elaboration except the audit')
    parser.add_argument('--kernel', action='store_true',help='recheck the proof dependency closure')
    args = parser.parse_args()
    if not args.prepare and args.compact is None:
        parser.error('provide --compact or request --prepare')
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True)
    else:
        out = Path(tempfile.mkdtemp(prefix='gross-lean-'))
    print('Isolated output:',out,flush=True)
    order = prepare(args,out)
    if not args.prepare:
        build(args,out,order)
