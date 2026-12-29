"""Elaborate the paper statement with only mathlib, then check the proof in the project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPER = 'TFIMCKG.Reader.paper'
EXPLICIT = 'TFIMCKG.Reader.explicitSquare'
READER = 'TFIMCKG.Reader.square'
MAIN = 'TFIMCKG.tfim_mixing_2d'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
LEAN = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
PINS = {
    'Sources.sha256': '2366ca74f314c1d10f0b46885a0cbdcc885163e2ff1d4acf2587cfb60ae1ecee',
    'verify.py': '937ec23ea047c3488398aeecc4bf789ac3d578ae38d64d3174d671a7470a1a60',
    'Manuscript.lean.txt': '40da269838ed67ac3af8b93c4777da81b506738b3458bdd7205bffdb2285a013',
    'MathlibStatement.lean.txt': '1e797421232af02b604e883b3c365d07ed5e9133143592e22f328b1db4d510dd',
    'ExplicitTests.lean.txt': 'dd58c27a61264957fd36b465e75d018063ee5aa449f55d182fbfc62ee9330532',
    'Explicit.lean.txt': '8dda59ca710c02bc2b9e32d5ea8aa6a7ab003bf6b88066959d162726b299bbc1',
}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def inspect_export(path):
    """Check the type of the final declaration and that the statement is a definition."""
    names = [()]
    axioms = []
    proofs = set()
    prop = paper_name = paper_expr = None
    digest = hashlib.sha256()
    last = None
    with path.open('rb') as f:
        for row in f:
            last = row
            digest.update(row)
            if row.startswith(b'{"in":'):
                item = json.loads(row)
                part = item.get('str', item.get('num'))
                require(item['in'] == len(names), 'Unexpected name index')
                names.append(names[part['pre']] + (part.get('str', part.get('i')),))
            elif prop is None and b'"sort":0}' in row:
                prop = json.loads(row)['ie']
            elif row.startswith(b'{"axiom":'):
                item = json.loads(row)['axiom']
                require(not item['isUnsafe'], 'Unexpected non-total axiom')
                axioms.append(names[item['name']])
            elif row.startswith((b'{"def":', b'{"thm":', b'{"opaque":')):
                kind, item = next(iter(json.loads(row).items()))
                name = names[item['name']]
                require('value' in item and not item.get('isUnsafe')
                        and item.get('safety', 'safe') == 'safe', 'Incomplete declaration')
                if name == tuple(PAPER.split('.')):
                    require(kind == 'def' and item['type'] == prop and not item['levelParams'],
                            'The paper statement must define a proposition')
                    paper_name = item['name']
                if kind == 'thm':
                    proofs.add(name)
            elif paper_name is not None and row.startswith(b'{"const":'):
                item = json.loads(row)
                if item['const'] == {'name': paper_name, 'us': []}:
                    paper_expr = item['ie']
    require(last and last.startswith(b'{"thm":'), 'Missing final theorem')
    root = json.loads(last)['thm']
    require(paper_expr is not None and root['type'] == paper_expr and not root['levelParams']
            and names[root['name']] == tuple(EXPLICIT.split('.')), 'Wrong final theorem or type')
    require(all(tuple(s.split('.')) in proofs for s in (MAIN, READER, EXPLICIT)),
            'Missing theorem in trace')
    require(len(axioms) == 3 and set(axioms) == {tuple(a.split('.')) for a in AXIOMS},
            'Unexpected axioms')
    print('Verified the definition of', PAPER, 'and the type of', EXPLICIT, flush=True)
    print('Export SHA-256', digest.hexdigest(), path.name, flush=True)


def check_prefix(before, after):
    with before.open('rb') as a, after.open('rb') as b:
        for block in iter(lambda: a.read(2 ** 20), b''):
            require(b.read(len(block)) == block, 'The two exports have different initial records')
        require(bool(b.read(1)), 'No proof after the initial records')
    print('Verified all', before.stat().st_size, 'bytes of the independent prefix.', flush=True)


def nanoda(binary, path, names, proofs):
    config = {
        'export_file_path': path.name,
        'permitted_axioms': AXIOMS,
        'unpermitted_axiom_hard_error': True,
        'nat_extension': True,
        'string_extension': True,
        'print_success_message': True,
        'pp_declars': names,
        'pp_options': {'proofs': proofs, 'width': 100},
        'pp_to_stdout': True,
    }
    (path.parent / 'check.json').write_text(json.dumps(config, indent=2) + '\n')
    report = subprocess.check_output([binary('nanoda_bin'), 'check.json'], cwd=path.parent, text=True)
    require(all(name in report for name in names)
            and re.search(r'Checked [1-9][0-9]* declarations with no errors', report),
            'Unexpected Nanoda result')
    (path.parent / 'Nanoda.txt').write_text(report)
    print(report.strip().splitlines()[-1], flush=True)


def run(temporary, out, fresh, reader_first):
    for name, pin in PINS.items():
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == pin,
                'File does not match review: ' + name)
    audit = runpy.run_path(str(HERE / 'verify.py'))
    audit['source_check'](True)
    lake = audit['lake']
    require(lake('env', 'lean', '--githash').strip() == LEAN, 'Use the pinned Lean 4.35.0')
    lake('build', '+' + audit['ENTRY'] + ':olean')
    tool = Path(lake('env', 'lean', '--print-prefix').strip()) / 'bin'

    def binary(name):
        return str(tool / (name + ('.exe' if os.name == 'nt' else '')))

    def source(mod):
        f = temporary / (mod + '.lean')
        f.write_bytes((HERE / (f.name + '.txt')).read_bytes())
        return f

    # Before any local proof files are present, give Lean only the dependency directories.
    paths = lake('env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    packages = (ROOT / '.lake/packages').resolve()
    dirs = [str(Path(p).resolve()) for p in paths if p and packages in Path(p).resolve().parents]
    require(dirs, 'Missing local package directories')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dirs))
    env.pop('LEAN_SRC_PATH', None)
    env.pop('LEAN_SYSROOT', None)
    statement = source('MathlibStatement')

    def separate(*args):
        result = subprocess.run([binary('lean'), *args], cwd=temporary, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        require(result.returncode == 0, result.stdout)
        return result.stdout

    deps = {Path(p).resolve() for p in separate('--deps', statement).splitlines()}
    direct = re.findall(r'^public import (Mathlib\.[.\w]+)$', statement.read_text(), re.M)
    standard = (tool.parent / 'lib/lean/Init.olean').resolve()
    expected = {standard} | {Path(d) / (m.replace('.', '/') + '.olean')
                             for m in direct for d in dirs
                             if (Path(d) / (m.replace('.', '/') + '.olean')).is_file()}
    require(len(direct) == 6 and len(expected) == 7 and deps == expected,
            'The statement may import only Init and the six mathlib modules')
    output = separate('-R', temporary, '-o', statement.with_suffix('.olean'), statement)
    require(not output.strip(), output)
    print('Elaborated the statement without the project on the Lean search path.', flush=True)
    # Export the definition before even loading the project. In the direct export,
    # these exact bytes must precede the proof and all remaining dependencies.
    if out is not None:
        out.mkdir()
        standalone = out / 'statement' / 'Square.ndjson'
        standalone.parent.mkdir()
        isolated = dict(env, LEAN_PATH=os.pathsep.join([str(temporary)] + dirs))
        with standalone.open('xb') as f:
            subprocess.run([binary('leanexport'), 'MathlibStatement', '--', PAPER],
                           cwd=temporary, env=isolated, stdout=f, check=True)
        # Nanoda 0.4.19 needs full printing to render this definition's dependent lets.
        nanoda(binary, standalone, [PAPER], True)

    for mod, names in [('Manuscript', [MAIN, READER]), ('Explicit', [EXPLICIT])]:
        f = source(mod)
        output = lake('env', 'lean', '-R', temporary, '-o', f.with_suffix('.olean'), f,
                      extra_path=temporary)
        print(output, end='')
        require(not re.search(r'\b(warning|error):', output), 'Proof diagnostics')
        audit['check_names'](output, names)
    tests = source('ExplicitTests')
    output = lake('env', 'lean', tests, extra_path=temporary)
    require(not output.strip(), output)
    print('Checked direct application and the critical input witness.', flush=True)
    modules = ['MathlibStatement', 'Manuscript', 'Explicit']
    output = lake('env', 'leanchecker', '--verbose', *modules, extra_path=temporary)
    require(set(re.findall(r'^replaying (\S+)$', output, re.M)) == set(modules),
            'Individual replay did not cover all three modules')
    print('Replayed all three modules.', flush=True)
    if fresh:
        output = lake('env', 'leanchecker', '--verbose', '--fresh', 'Explicit', extra_path=temporary)
        require('replaying Explicit with --fresh' in output.splitlines(), 'Missing fresh replay')
        print('Replayed the proof with all imports in an empty environment.', flush=True)
    if out is None:
        return

    path = out / 'Square.ndjson'
    env = dict(os.environ, LEAN_PATH=str(temporary))

    def export(file, module, *roots):
        with file.open('xb') as f:
            subprocess.run(['lake', 'env', 'leanexport', module, '--', *roots],
                           env=env, stdout=f, check=True)

    if reader_first:
        before = temporary / 'Reader.ndjson'
        export(before, 'Manuscript', READER)
        export(path, 'Explicit', READER, EXPLICIT)
        check_prefix(before, path)
    else:
        export(path, 'Explicit', EXPLICIT)
        check_prefix(standalone, path)
    inspect_export(path)
    subprocess.run([binary('leanchecker'), '--from-export', path.name], cwd=out, check=True)
    nanoda(binary, path, [READER, EXPLICIT], False)
    subprocess.run([binary('lean4lean'), '--import', path.name], cwd=out, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='Also replay the entire import closure')
    parser.add_argument('--out', type=Path, help='Export to an unused directory and run three checkers')
    parser.add_argument('--reader-first', action='store_true',
                        help='Use the Stage 19 reader certificate as the byte prefix instead')
    args = parser.parse_args()
    if args.reader_first and not args.out:
        parser.error('--reader-first needs --out')
    out = args.out.resolve() if args.out else None
    os.chdir(ROOT)
    with TemporaryDirectory() as d:
        run(Path(d).resolve(), out, args.fresh, args.reader_first)
    print('EXPLICIT STATEMENT PASSED', flush=True)
