"""Check seven local contrasts and eleven kernel rejections for the 2D theorem.

The original proof must pass both before and after the eleven substitutions.
The seven local tests distinguish mathematical ingredients. They make no
assertion about the truth or provability of any altered mixing bound.
Run from the project root with Python 3 and the pinned Lean toolchain.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

DOCS = Path(__file__).resolve().parent
ROOT = DOCS.parent
SRC = ROOT / 'TFIMCKG' / 'Unconditional'
LOCAL = {1: 'exchange', 2: 'boundary', 3: 'transverse', 4: 'longitudinal',
         7: 'fourier', 8: 'shift', 18: 'clock'}
NAMES = ['TFIMCKG.CheckComponents.' + n for n in LOCAL.values()]
INPUTS = {
    DOCS / 'Components.lean.txt': '99fb58f0f0c6343fa3297d66cff9649c73752bbc05b2ccaeae7c0f15fb9696e0',
    SRC / 'sensitivity.py': 'df1305558c88702d476d6a086bc0614dc117ca11750beacab3c8debae17ba71b',
    SRC / 'statement.py': '5bc3826760dabb42c57bdd06d03ba5486125ff6db57160c6e0a007df591ca6d7',
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda: f.read(2**20), b''):
            h.update(b)
    return h.hexdigest()


def final_mismatch(msg, target):
    lines = msg.splitlines()
    return ('leanchecker found a problem in Explicit' in lines and 'replaying Explicit' in lines and
            re.search(r"(?m)^(?:uncaught exception: )?while replaying declaration '" +
                      re.escape(target) + r"':\n\(kernel\) (?:application|declaration) type mismatch\b",
                      msg) is not None)


def check_excerpts(text, cases, tests):
    """Tie the test expressions to the two texts, including the use of the clock."""
    lines = text.splitlines()

    def block(a, b):
        return '\n'.join(lines[a-1:b])

    def variant(i, s):
        label, old, new = cases[i-1]
        require(s.count(old) == 1 and old != new, 'Check source fragment for ' + label)
        return s.replace(old, new)

    def exponent(s):
        return s.split('NormedSpace.exp ')[1].split(' ρ -')[0]

    require(len(cases) == 18, 'Unexpected test list')
    require(tests.split('/-!')[0] == text.split('/-!')[0], 'Check imports')
    for i, n in LOCAL.items():
        focus = tests.split('theorem ' + n + ' :\n')[1].split('\n\n')[0]
        # The unused lambda variable has an underscore in the local checks.
        focus = focus.replace('fun _L x r s =>', 'fun L x r s =>')
        if i in (1, 3, 4):
            for s in [block(29, 34), block(42, 50), block(51, 53)]:
                require(s in focus, 'Check Hamiltonian fragment in ' + n)
        if i in (1, 3):
            alt = variant(i, block(51, 53)).replace('let Q ', 'let QAlt ')
            require(alt in focus, 'Check modified Hamiltonian in ' + n)
        elif i == 2:
            s = block(42, 44)
            require(s in focus and variant(i, s).replace('let near ', 'let nearAlt ') in focus,
                    'Check boundary fragment')
        elif i == 4:
            s = block(58, 58).strip()
            require(block(37, 38) in focus and s in focus and
                    variant(i, s).replace('let H ', 'let HAlt ') in focus, 'Check field')
        elif i == 7:
            s = block(75, 75).strip().split(' •')[0]
            require(variant(i, s) + ' <\n  ' + s in focus, 'Check Fourier prefactor')
        elif i == 8:
            s = block(73, 73).strip()
            require(s in focus and variant(i, s).replace('let γ ', 'let γAlt ') in focus,
                    'Check frequency shift')
        elif i == 18:
            s = block(93, 93)
            pair = exponent(s) + ' ≠ ' + exponent(variant(i, s))
            require(block(29, 31) in focus and pair in focus, 'Check clock scaling')
    print('Checked seven source comparisons against the statement and variant list.', flush=True)


def check_export(path, expected):
    """Require actual theorem records for all seven roots as well as the axiom policy."""
    names = [()]
    axioms = []
    found = set()
    targets = {tuple(n.split('.')) for n in NAMES}
    with path.open('rb') as inp:
        for row in inp:
            if row.startswith(b'{"in":'):
                item = json.loads(row)
                part = item.get('str', item.get('num'))
                require(item['in'] == len(names), 'Unexpected name index')
                names.append(names[part['pre']] + (part.get('str', part.get('i')),))
            elif row.startswith(b'{"axiom":'):
                item = json.loads(row)['axiom']
                axioms.append(names[item['name']])
            elif row.startswith(b'{"thm":'):
                item = json.loads(row)['thm']
                name = names[item['name']]
                if name in targets:
                    require(name not in found and 'value' in item and not item['levelParams'],
                            'Duplicate or incomplete test theorem')
                    found.add(name)
    require(found == targets, 'Incomplete export of test theorems')
    require(len(axioms) == len(expected) and set(axioms) == {tuple(n.split('.')) for n in expected},
            'Unexpected axioms in component export')
    print('Found all seven theorem bodies. Export SHA-256', digest(path), flush=True)


def main(work, out, local_only):
    for path, pin in INPUTS.items():
        require(digest(path) == pin, 'Input changed: ' + path.name)
    driver = runpy.run_path(str(SRC / 'statement.py'))
    for name, pin in driver['PINS'].items():
        require(digest(SRC / name) == pin, 'Statement input changed: ' + name)
    tests = (DOCS / 'Components.lean.txt').read_text(encoding='utf-8')
    original = (SRC / 'MathlibStatement.lean.txt').read_text(encoding='utf-8')
    cases = runpy.run_path(str(SRC / 'sensitivity.py'))['CASES']
    check_excerpts(original, cases, tests)
    verifier = runpy.run_path(str(SRC / 'verify.py'))
    verifier['source_check'](True)
    lake = verifier['lake']
    require(lake('env', 'lean', '--githash').strip() == driver['LEAN'], 'Wrong Lean')
    if not local_only:
        lake('build', '+' + verifier['ENTRY'] + ':olean')
    packages = (ROOT / '.lake/packages').resolve()
    paths = lake('env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    paths = [Path(p).resolve() for p in paths if p]
    isolated = [p for p in paths if packages in p.parents]
    require(isolated and len(paths) > len(isolated), 'Check search path')
    tool = Path(lake('env', 'lean', '--print-prefix').strip()) / 'bin'

    def binary(exe):
        return tool / (exe + ('.exe' if os.name == 'nt' else ''))

    def run(folder, search, exe, *argv, rejection=False, output=None):
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
        env.pop('LEAN_SRC_PATH', None)
        env.pop('LEAN_SYSROOT', None)
        p = subprocess.run([binary(exe), *argv], cwd=folder, env=env, text=True,
                           stdout=output if output is not None else subprocess.PIPE,
                           stderr=None if output is not None else subprocess.STDOUT)
        msg = p.stdout or ''
        if rejection:
            require(p.returncode == 1 and final_mismatch(msg, driver['EXPLICIT']),
                    'Expected a type mismatch in the final theorem.\n' + msg[:1000])
        else:
            require(p.returncode == 0 and 'warning:' not in msg and 'error:' not in msg, msg[:2000])
        return msg

    def compile_file(folder, search, name, targets=None):
        result = run(folder, search, 'lean', '-R', folder, '-o', name + '.olean', name + '.lean')
        if targets is not None:
            verifier['check_names'](result, targets)
        else:
            require(not result.strip(), result)

    local = work / 'examples'
    local.mkdir()
    (local / 'Components.lean').write_text(tests, encoding='utf-8')
    deps = {Path(p).resolve() for p in run(local, isolated, 'lean', '--deps', 'Components.lean').splitlines()}
    modules = re.findall(r'^public import (Mathlib\.[.\w]+)$', tests, re.M)
    allowed = {(tool.parent / 'lib/lean/Init.olean').resolve()}
    allowed.update(p / (m.replace('.', '/') + '.olean') for p in isolated for m in modules
                   if (p / (m.replace('.', '/') + '.olean')).is_file())
    require(len(modules) == 6 and len(allowed) == 7 and deps == allowed, 'Unexpected imports')
    compile_file(local, isolated, 'Components', NAMES)
    replay = run(local, [local, *isolated], 'leanchecker', '--verbose', 'Components')
    require('replaying Components' in replay.splitlines(), 'Missing component replay')
    print('Seven comparisons passed with Init and six mathlib imports.', flush=True)

    out.mkdir()
    export = out / 'Components.ndjson'
    with export.open('xb') as f:
        run(local, [local, *isolated], 'leanexport', 'Components', '--', *NAMES, output=f)
    check_export(export, driver['AXIOMS'])
    print(run(out, [], 'leanchecker', '--from-export', export.name).strip(), flush=True)
    # Print axioms. The optional Nanoda printer for dependent lets is not used.
    driver['nanoda'](binary, export, [], False)
    print(run(out, [], 'lean4lean', '--import', export.name).strip(), flush=True)
    if local_only:
        print('COMPONENT CHECKS PASSED')
        return

    def statement(sub, text):
        sub.mkdir()
        (sub / 'MathlibStatement.lean').write_text(text, encoding='utf-8')
        compile_file(sub, isolated, 'MathlibStatement')

    clean = work / 'original'
    proof = work / 'proof'
    statement(clean, original)
    proof.mkdir()
    for name, targets in [('Manuscript', [driver['MAIN'], driver['READER']]),
                          ('Explicit', [driver['EXPLICIT']])]:
        (proof / (name + '.lean')).write_bytes((SRC / (name + '.lean.txt')).read_bytes())
        compile_file(proof, [clean, proof, *paths], name, targets)
    objects = {p: digest(p) for p in proof.glob('*.olean*')}
    require(len(objects) == 6, 'Missing proof object parts')

    def replay_final(sub, altered):
        require(all(digest(p) == pin for p, pin in objects.items()), 'Changed proof object')
        msg = run(sub, [sub, proof, *paths], 'leanchecker', '--verbose', 'Explicit', rejection=altered)
        if not altered:
            require('replaying Explicit' in msg.splitlines(), 'Missing original replay')
            print('Original proof accepted.', flush=True)

    replay_final(clean, False)
    rejected = 0
    for i, (label, old, new) in enumerate(cases, 1):
        if i in LOCAL:
            continue
        require(old != new and original.count(old) == 1, 'Check substitution for ' + label)
        sub = work / str(i)
        statement(sub, original.replace(old, new))
        replay_final(sub, True)
        print('Kernel type mismatch in the unchanged theorem for', label, flush=True)
        rejected += 1
    require(rejected == 11, 'Unexpected mismatch count')
    replay_final(clean, False)
    print('COMPONENT AND REPLAY CHECKS PASSED')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-only', action='store_true', help='Only run the seven isolated comparisons')
    parser.add_argument('--out', type=Path, help='New directory for the export and Nanoda report')
    args = parser.parse_args()
    saved = args.out.resolve() if args.out else None
    if saved:
        require(not saved.exists(), 'Choose a new output directory')
    os.chdir(ROOT)
    with TemporaryDirectory() as t:
        work = Path(t).resolve()
        main(work, saved or work / 'export', args.local_only)
