"""Check that 18 transcription changes affect the value defined by the Lean statement.

Every file written by the tests goes to a temporary directory. The compiled
proof, the project files and the reviewed statement on disk remain unchanged.
For selected variants, replay the unchanged proof and require a kernel mismatch.
A mismatch concerns this particular proof term. It does not disprove a variant.
"""
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = [
    ('exchange sign', '-k * ∑ e ∈ bonds', 'k * ∑ e ∈ bonds'),
    ('boundary selection', 'if p then decide', 'if !p then decide'),
    ('transverse sign', '((-g : ℝ) : ℂ)', '((g : ℝ) : ℂ)'),
    ('longitudinal field sign', 'Q L false k - (v : ℂ)', 'Q L false k + (v : ℂ)'),
    ('order of limits', 'limUnder (𝓝[>] (0 : ℝ)) (fun v => limUnder atTop (mean k v))',
     'limUnder atTop (fun R => limUnder (𝓝[>] (0 : ℝ)) (fun v => mean k v R))'),
    ('threshold strictness', '0 < m k}', '0 ≤ m k}'),
    ('Fourier prefactor', '2 / Real.pi', '1 / Real.pi'),
    ('Gaussian shift', '(ω + 1) ^ 2', '(ω - 1) ^ 2'),
    ('coherent sign', '(-Complex.I) • (B * ρ', '(Complex.I) • (B * ρ'),
    ('initial states', 'ρ.PosSemidef ∧', 'ρ.IsHermitian ∧'),
    ('half norm', 'trace.re / 2 = d', 'trace.re / 3 = d'),
    ('accuracy endpoint', 'sSup (D L p t) ≤ ε', 'sSup (D L p t) < ε'),
    ('disordered field range', '0 < g → K < κ', '0 ≤ g → K < κ'),
    ('critical size cutoff', '8 ≤ L →', '1 ≤ L →'),
    ('critical polynomial', '((L : ℝ)+2)^C', '((L : ℝ)+1)^C'),
    ('ordered phase strictness', '0 < g → κ < K', '0 < g → κ ≤ K'),
    ('exponential size cutoff', '3 ≤ L →', '1 ≤ L →'),
    ('clock speed', '((t : ℂ) • T L p) ρ', '(((2 * t : ℝ) : ℂ) • T L p) ρ'),
]


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def main(temp):
    driver = HERE / 'statement.py'
    require(digest(driver) == '5bc3826760dabb42c57bdd06d03ba5486125ff6db57160c6e0a007df591ca6d7',
            'Check the verification driver')
    reader = HERE / 'PaperDiff.lean.txt'
    require(digest(reader) == 'afd9d7c6d9a00fb6f35076218adb65d2a0b8e1097921b80e9c80e16b931c61c5',
            'Check the expression comparison program')
    probe = temp / 'PaperDiff.lean'
    probe.write_bytes(reader.read_bytes())
    audit = runpy.run_path(str(driver))
    for name, pin in audit['PINS'].items():
        require(digest(HERE / name) == pin, 'Review input changed: ' + name)
    checks = runpy.run_path(str(HERE / 'verify.py'))
    checks['source_check'](True)
    lake = checks['lake']
    require(lake('env', 'lean', '--githash').strip() == audit['LEAN'], 'Check the toolchain')
    lake('build', '+' + checks['ENTRY'] + ':olean')
    binaries = Path(lake('env', 'lean', '--print-prefix').strip()) / 'bin'
    paths = lake('env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    paths = [str(Path(p).resolve()) for p in paths if p]
    packages = (ROOT / '.lake/packages').resolve()
    isolated = [p for p in paths if packages in Path(p).parents]
    require(isolated and len(paths) > len(isolated), 'Check package and project paths')
    text = (HERE / 'MathlibStatement.lean.txt').read_text()
    compiled = temp / 'proof'
    compiled.mkdir()

    def invoke(cwd, search, exe, *args):
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
        env.pop('LEAN_SRC_PATH', None)
        env.pop('LEAN_SYSROOT', None)
        binary = binaries / (exe + ('.exe' if os.name == 'nt' else ''))
        return subprocess.run([binary, *args], cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)

    def statement(folder, source):
        (folder / 'MathlibStatement.lean').write_text(source)
        p = invoke(folder, isolated, 'lean', '-R', folder, '-o', 'MathlibStatement.olean',
                   'MathlibStatement.lean')
        require(p.returncode == 0 and not p.stdout.strip(), 'Invalid test proposition\n' + p.stdout)

    original = temp / 'original'
    original.mkdir()
    statement(original, text)
    for name, targets in [('Manuscript', [audit['MAIN'], audit['READER']]),
                          ('Explicit', [audit['EXPLICIT']])]:
        filename = name + '.lean'
        (compiled / filename).write_bytes((HERE / (filename + '.txt')).read_bytes())
        p = invoke(compiled, [original, compiled, *paths], 'lean', '-R', compiled,
                   '-o', name + '.olean', filename)
        require(p.returncode == 0 and 'warning:' not in p.stdout, p.stdout)
        checks['check_names'](p.stdout, targets)
    objects = {f: digest(f) for f in compiled.glob('*.olean*')}
    require(len(objects) == 6, 'Expected public, private and server data for both proof modules')

    def replay(folder):
        require(all(digest(f) == value for f, value in objects.items()), 'Proof bytes changed')
        return invoke(folder, [folder, compiled, *paths], 'leanchecker', '--verbose', 'Explicit')

    def compare(folder, same):
        proof = compiled / 'Explicit.olean'
        model = 'MathlibStatement.olean'
        result = invoke(temp, [], 'lean', '--run', probe, 'same' if same else 'different',
                        proof, original / model, folder / model)
        expected = 'SAME' if same else 'DIFFERENT'
        require(result.returncode == 0 and result.stdout.strip() == expected + ' PROPOSITION EXPRESSION',
                'Expression comparison failed.\n' + result.stdout)

    def baseline():
        p = replay(original)
        require(p.returncode == 0 and 'replaying Explicit' in p.stdout.splitlines(), p.stdout)
        print('Original definition and proof accepted.', flush=True)

    reference = temp / 'reference'
    reference.mkdir()
    statement(reference, text)
    compare(reference, True)
    baseline()
    mismatches = {'order of limits', 'critical size cutoff'}
    for i, (label, old, new) in enumerate(CASES, 1):
        require(text.count(old) == 1 and old != new, 'Check the substitution for ' + label)
        line = text[:text.index(old)].count('\n') + 1
        sub = temp / str(i)
        sub.mkdir()
        statement(sub, text.replace(old, new))
        compare(sub, False)
        print(f'Line {line}, {label}. New proposition compiled and differed.', flush=True)
        if label in mismatches:
            p = replay(sub)
            require(p.returncode == 1 and 'leanchecker found a problem in Explicit' in p.stdout
                    and any('(kernel) ' + word + ' type mismatch' in p.stdout
                            for word in ('application', 'declaration'))
                    and audit['EXPLICIT'] in p.stdout, label + '\n' + p.stdout[:1500])
            print('Kernel rejected the unchanged proof at', label, flush=True)
    baseline()
    print('TRANSCRIPTION CONTROLS PASSED', len(CASES), flush=True)


if __name__ == '__main__':
    os.chdir(ROOT)
    with TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
