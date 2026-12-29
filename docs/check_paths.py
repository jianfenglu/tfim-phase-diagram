"""Trace the two-dimensional theorem through already checked proof exports.

Run after TFIMCKG/Unconditional/statement.py. Only Python and the exported
files are required. Compare every reported source path to literal name
references in types or values. Compare the independent proposition's graph
to its embedded copy and check both against the pinned record.

This supplements the proof checkers. A dependency graph alone cannot
certify a theorem. All counts include declarations from Lean and mathlib.
"""

import argparse
from array import array
from collections import Counter, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REFERENCE = 'e977f0ff09f2a011438c9b411ee7236714201a18afbdaecaf19d2d50cbfa0f5d'
NORMAL_PROOF = '1c8d435f41a1530331886dd68dcf7cfd1d48dcea8573346b8a96bc3c09cdc963'
NORMAL_STATEMENT = '9c4343c243903810bff6dc4e3ffb086607a4720221432af1f4fad74f22d1bc41'
COMPARISON = 'c43a4d7db0a8ea5428025c300ab301ebbe4ba184bb794798f08227ace476b69c'

READER_FIRST = '26ce3f31a3a1502d6a62dfc61de80ceefe4dff3514c84925586d5ff42c0373ba'
DIRECT = 'b44d4c83d7a1de9f4625c880aad87f175f096034711500dd9880b174e6b0e945'
STATEMENT = 'a28c1e159f9ea357bcd8259c4b440bd83e10589bc99cf1760f5b2d51a5974b8c'
LEAN = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
AXIOMS = {'Classical.choice', 'propext', 'Quot.sound'}
ROOT = 'TFIMCKG.Reader.explicitSquare'
PAPER = 'TFIMCKG.Reader.paper'
READER = 'TFIMCKG.Reader.square'
MIX = 'TFIMCKG.tfim_mixing_2d'
BRANCHES = [
    'TFIMCKG.Mixing.' + n
    for n in (
        'rapidMixing',
        'criticalSlowdown',
        'criticalMixing',
        'orderedSlowdown',
        'exponentialUpper',
    )
]
APP = re.compile(rb'{"app":{"arg":([0-9]+),"fn":([0-9]+)},"ie":([0-9]+)}\n')


def require(b, msg):
    if not b:
        raise ValueError(msg)


def encode(x):
    return json.dumps(x, ensure_ascii=False, separators=(',', ':'))


def rows(path):
    if path.is_dir():
        for name in ('certificate/Square.ndjson.gz', 'explicit/Continuation.ndjson.gz'):
            with gzip.open(path / name, 'rb') as f:
                yield from f
    else:
        with path.open('rb') as f:
            yield from f


def compare_manifest(file, expected):
    # Source rebuilds can assign different display names to bound variables.
    # Check all declaration blocks via the independently recorded Stage 20 digest.
    tool = HERE.parent / 'TFIMCKG' / 'Unconditional' / 'compare_roots.py'
    require(
        hashlib.sha256(tool.read_bytes()).hexdigest() == COMPARISON, 'Comparison utility changed'
    )
    print('Using the Stage 20 comparison for a different export byte sequence.', flush=True)
    out = subprocess.check_output([sys.executable, '-B', tool, '--alpha', file], text=True)
    require(out.splitlines()[-1] == 'Manifest SHA-256 ' + expected, 'Different declaration blocks')
    print('Compared every declaration under Lean.Expr.eqv for binder annotations.', flush=True)


def parse(input_file, isolated=False):
    # Expression slots store earlier slot numbers + 1, negative constant name
    # indices or zero. Names retain string/numeric components as distinct types.
    first, second, third = (array('i', [0]) for _ in range(3))
    names = [()]
    blocks = {}
    kinds = Counter()
    total = 0
    hasher = hashlib.sha256()

    def consume(kind, d):
        i = d['name']
        require(i != 0 and i < len(names) and i not in blocks, 'missing or repeated name')
        require(
            not d.get('isUnsafe') and d.get('safety', 'safe') == 'safe', 'non-total declaration'
        )
        require(kind not in ('thm', 'def', 'opaque') or 'value' in d, 'missing body')
        refs = set(d.get('all', [])) | set(d.get('ctors', []))
        if 'induct' in d:
            refs.add(d['induct'])
        rule_terms = []
        for rule in d.get('rules', []):
            refs.add(rule['ctor'])
            rule_terms.append(rule['rhs'] + 1)
        refs.discard(i)
        blocks[i] = (kind, d['type'] + 1, d.get('value', -1) + 1, refs, rule_terms)
        kinds[kind] += 1

    for row in rows(input_file):
        hasher.update(row)
        total += len(row)
        m = APP.fullmatch(row)
        if m:
            x, y, e = map(int, m.groups())
            require(e + 1 == len(first) and 0 <= x < e and 0 <= y < e, 'bad application')
            first.append(x + 1)
            second.append(y + 1)
            third.append(0)
            continue
        rec = json.loads(row)
        if 'ie' in rec:
            e = rec.pop('ie')
            require(len(first) == e + 1, 'bad expression index')
            ((k, v),) = rec.items()
            x = y = z = 0
            if k == 'const':
                x = -v['name']
                require(0 < -x < len(names), 'bad constant index')
            elif k in ('lam', 'forallE'):
                x, y = v['type'] + 1, v['body'] + 1
            elif k == 'app':
                x, y = v['arg'] + 1, v['fn'] + 1
            elif k == 'letE':
                x, y, z = v['type'] + 1, v['value'] + 1, v['body'] + 1
            elif k == 'proj':
                x, y = v['struct'] + 1, -v['typeName']
                require(0 < -y < len(names), 'bad projection type')
            else:
                require(k in ('sort', 'natVal', 'strVal', 'bvar'), 'unknown expression ' + k)
            require(max(x, y, z) <= e, 'forward expression reference')
            first.append(x)
            second.append(y)
            third.append(z)
        elif 'in' in rec:
            require(rec['in'] == len(names), 'bad name index')
            data = rec.get('str', rec.get('num'))
            names.append(names[data['pre']] + (data.get('str', data.get('i')),))
        elif 'il' in rec:
            continue
        elif 'meta' in rec:
            require(
                total == len(row)
                and rec['meta']['lean']['githash'] == LEAN
                and rec['meta']['format']['version'] == '3.1.0',
                'unexpected toolchain',
            )
        else:
            ((k, v),) = rec.items()
            if k == 'inductive':
                for part in ('types', 'ctors', 'recs'):
                    for decl in v[part]:
                        consume(part, decl)
            else:
                require(k in ('thm', 'def', 'opaque', 'quot', 'axiom'), 'unknown declaration ' + k)
                consume(k, v)
    expected = STATEMENT if isolated else READER_FIRST if input_file.is_dir() else DIRECT
    print('Export SHA-256', hasher.hexdigest(), flush=True)
    if hasher.hexdigest() != expected:
        require(input_file.is_file(), 'The compressed certificate has changed')
        compare_manifest(input_file, NORMAL_STATEMENT if isolated else NORMAL_PROOF)
    require(
        (len(blocks), len(first) - 1) == ((43080, 4467986) if isolated else (98327, 21371560)),
        'incorrect expression or declaration counts',
    )
    print(
        'Parsed',
        total,
        'bytes,',
        len(first) - 1,
        'expressions and',
        len(blocks),
        'declarations.',
        flush=True,
    )

    def closure(stack):
        used = set()
        seen = set()
        while stack:
            j = stack.pop()
            if j < 0:
                used.add(-j)
            elif j and j not in seen:
                seen.add(j)
                a, b, c = first[j], second[j], third[j]
                if a:
                    stack.append(a)
                if b:
                    stack.append(b)
                if c:
                    stack.append(c)
        return used

    labels = {i: '.'.join(map(str, names[i])) for i in blocks}
    symbols = {names[i]: i for i in blocks}
    require(len(symbols) == len(blocks), 'duplicate declaration component list')
    graph = {}
    for i, (k, t, b, metadata, rules) in blocks.items():
        ts, bs = closure([t]), closure([b])
        other = metadata | closure(list(rules))
        dependency = ts | bs | other
        if not all(j in blocks for j in dependency):
            raise ValueError(str((labels[i], [names[u] for u in dependency if u not in blocks])))
        graph[i] = (k, ts, bs, other)
    p = symbols[tuple(PAPER.split('.'))]
    if isolated:
        require(
            tuple(ROOT.split('.')) not in symbols and blocks[p][0] == 'def',
            'incorrect standalone statement',
        )
    else:
        r = symbols[tuple(ROOT.split('.'))]
        expr = blocks[r][1]
        require(
            blocks[p][0] == 'def'
            and blocks[r][0] == 'thm'
            and first[expr] == -p
            and not second[expr]
            and not third[expr],
            'theorem is not at the literal independent definition',
        )
    key = {i: encode(names[i]) for i in blocks}
    fingerprint = hashlib.sha256()
    for i in sorted(blocks, key=key.get):
        k, *sets = graph[i]
        record = [key[i], k, *(sorted(map(key.get, s)) for s in sets)]
        fingerprint.update(encode(record).encode() + b'\n')
    print('Canonical graph SHA-256', fingerprint.hexdigest(), flush=True)
    return labels, symbols, graph, dict(sorted(kinds.items())), fingerprint.hexdigest()


def reachable_fingerprint(sym, graph, selected):
    keys = {i: encode(k) for k, i in sym.items() if i in selected}
    h = hashlib.sha256()
    for i in sorted(selected, key=keys.get):
        kind, *sets = graph[i]
        record = [keys[i], kind, *(sorted(keys[j] for j in s) for s in sets)]
        h.update(encode(record).encode() + b'\n')
    return h.hexdigest()


def evaluate_alone(path):
    labels, sym, g, counts, graph_sha = parse(path, isolated=True)
    seen = set()
    todo = [sym[tuple(PAPER.split('.'))]]
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(g[i][1] | g[i][2] | g[i][3])
    aides = sorted(labels[i] for i in seen if 'TFIMCKG.' in labels[i] and labels[i] != PAPER)
    unexpected = [
        n
        for n in aides
        if not re.fullmatch(
            r'(?:_private\.MathlibStatement\.[0-9]+\.)?TFIMCKG\.Reader\.paper\._proof_[0-9]+', n
        )
    ]
    print('Generated local proofs', len(aides), flush=True)
    require(not unexpected, 'unexpected name in isolated dependencies ' + repr(unexpected[:5]))
    digest = reachable_fingerprint(sym, g, seen)
    print('Isolated graph under paper', len(seen), digest)
    return dict(closure=len(seen), graph=digest, auxiliaries=aides)


def trace(export, reference_paths, alone):
    labels, symbols, g, counts, fingerprint = parse(export)

    def index(name):
        return symbols[tuple(name.split('.'))]

    def name(i):
        return labels[i]

    def paths(start, all_edges):
        src = index(start)
        queue = deque([src])
        parent = {src: None}
        while queue:
            i = queue.popleft()
            kind, ts, bs, other = g[i]
            edges = (ts | bs | other) if all_edges else bs
            for j in sorted(edges, key=name):
                if j not in parent:
                    parent[j] = i
                    queue.append(j)
        return parent

    def route(c, d):
        j = index(d)
        require(j in c, 'missing path to ' + d)
        rev = []
        while j is not None:
            rev.append(name(j))
            j = c[j]
        return list(reversed(rev))

    def ax(s):
        return {name(j) for j in s if g[j][0] == 'axiom'}

    require(ax(g) == AXIOMS, 'new axiom in the checked export')
    edges = []
    for line in reference_paths:
        require(line[0] in [MIX, *BRANCHES], 'unexpected starting point')
        for pos, (a, b) in enumerate(zip(line, line[1:])):
            field = 1 if a == MIX and pos == 0 else 2
            require(index(b) in g[index(a)][field], 'missing direct edge ' + a + ' to ' + b)
        edges.append(line)
    require(
        len(edges) == 24 and sum(line[0] == MIX for line in edges) == 8,
        'unexpected audit path count',
    )
    for b in BRANCHES:
        require(index(b) in g[index(MIX)][2] and g[index(b)][0] == 'thm', 'missing branch ' + b)
    outer = paths(ROOT, False)
    reader = paths(READER, False)
    proof_paths = [route(outer, READER), route(reader, MIX)]
    print('Checked all 24 reference chains from the source audit.')
    print('Proof references', ' / '.join(' -> '.join(p) for p in proof_paths))
    key_inputs = list(dict.fromkeys(line[-1] for line in edges if line[0] != MIX))
    sizes = {}
    witnesses = {}
    for title in [ROOT, PAPER, READER, MIX, *BRANCHES]:
        all_paths = paths(title, True)
        just_bodies = paths(title, False)
        sizes[title] = {
            'closure': len(all_paths),
            'axioms': sorted(ax(all_paths)),
            'bodies': len(just_bodies),
            'direct_body': len(g[index(title)][2]),
            'direct_type': len(g[index(title)][1]),
        }
        require(ax(all_paths).issubset(AXIOMS), 'unapproved reachable axiom')
        if title == PAPER:
            extra = sorted(
                name(i) for i in all_paths if 'TFIMCKG.' in name(i) and i != index(PAPER)
            )
            digest = reachable_fingerprint(symbols, g, all_paths)
            require(
                extra == alone['auxiliaries']
                and digest == alone['graph']
                and len(all_paths) == alone['closure'],
                'statement references differ from isolated export',
            )
            print(
                'Independent statement dependency graph matches, including all generated auxiliary proofs.'
            )
        if title == ROOT:
            extra_counts = dict(Counter(g[i][0] for i in g if i not in all_paths))
            require(extra_counts == {'recs': 980}, 'Unexpected extra declarations')
            print('Additional recursors outside the reference walk', 980)
        if title in BRANCHES:
            witnesses[title] = {
                n: route(just_bodies, n) for n in key_inputs if index(n) in just_bodies
            }
        print(title, sizes[title], flush=True)
    return {
        'isolated': alone,
        'graph_sha256': fingerprint,
        'declarations': counts,
        'checked_paths': edges,
        'proof_links': proof_paths,
        'roots': sizes,
        'branch_body_paths': witnesses,
    }


def load_paths(path, log):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == REFERENCE, 'Reference graph record changed')
    reference = json.loads(data)
    if log is not None:
        lines = log.read_text(encoding='utf-8').splitlines()
        require(
            'THEOREM DEPENDENCIES PASSED' in lines and lines[-1:] == ['VERIFICATION PASSED'],
            'Incomplete source audit',
        )
        chains = [
            line.split(' → ')
            for line in lines
            if line.startswith('TFIMCKG.') and ' → ' in line
        ]
        require(chains == reference['checked_paths'], 'Source audit paths differ')
        print('Source audit paths match the 24 recorded chains.')
    return reference


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', type=Path, help='Output directory of statement.py')
    parser.add_argument(
        '--kit',
        type=Path,
        help='Use a portable kit for the full proof, retaining the independent statement from PROOF',
    )
    parser.add_argument(
        '--audit', type=Path, help='Require the completed verify.py log with all 24 paths'
    )
    parser.add_argument(
        '--out', type=Path, help='Optional new file for the machine-readable report'
    )
    args = parser.parse_args()
    require(not args.out or not args.out.exists(), 'Choose a new output file')
    expected = load_paths(HERE / 'ProofPaths.json', args.audit)
    statement = args.proof / 'statement' / 'Square.ndjson'
    full = args.kit or args.proof / 'Square.ndjson'
    require(
        statement.is_file() and (full.is_file() if not args.kit else full.is_dir()),
        'Missing export',
    )
    alone = evaluate_alone(statement)
    require(alone == expected['isolated'], 'Unexpected isolated statement graph')
    data = trace(full, expected['checked_paths'], alone)
    require(data == expected, 'Reference data differs from the reviewed record')
    if args.out:
        with args.out.open('xb') as f:
            f.write(
                (json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False) + chr(10)).encode(
                    'utf-8'
                )
            )
    print('CERTIFICATE REFERENCE CHECK PASSED')


if __name__ == '__main__':
    main()
