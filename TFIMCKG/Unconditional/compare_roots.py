"""Compare checked Lean 4.35 exports across root orders and expression numbering.

This is a reproducibility check. Run proof checkers on each input separately.
For each declaration, resolve the references to names, levels, and expressions.
Keep bound variable indices. Ignore binder display names. The optional --alpha
mode also ignores the binderInfo annotation of lambdas and universal quantifiers,
following Lean.Expr.eqv. All other fields in the documented format remain in use.
Compute the SHA-256 digest of each resulting tree from leaves to root, then compare
the manifest of declaration blocks by name. Preserve order within mutual blocks.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

APP = re.compile(rb'\{"app":\{"arg":(\d+),"fn":(\d+)\},"ie":(\d+)\}\n')
KINDS = {'thm', 'def', 'opaque', 'quot', 'axiom', 'inductive'}
WATCH = {'TFIMCKG.Reader.paper', 'TFIMCKG.Reader.square', 'TFIMCKG.Reader.explicitSquare',
         'TFIMCKG.tfim_mixing_2d'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encode(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def resolved(path, alpha=False):
    names = [()]
    levels = [sha256(b'zero').digest()]
    expr = bytearray()
    blocks = {}
    fields = {}
    counts = Counter()
    watched = {}

    def get(i):
        if not 0 <= i < len(expr) // 32:
            raise ValueError('Expression index out of range')
        return expr[32*i:32*i+32]

    def declaration(d):
        for k in ['name', 'induct']:
            if k in d:
                d[k] = names[d[k]]
        for k in ['levelParams', 'all', 'ctors']:
            if k in d:
                d[k] = [names[n] for n in d[k]]
        for k in ['type', 'value']:
            if k in d:
                d[k] = get(d[k]).hex()
        for rule in d.get('rules', []):
            rule['ctor'] = names[rule['ctor']]
            rule['rhs'] = get(rule['rhs']).hex()

    with (gzip.open(path, 'rb') if path.suffix == '.gz' else path.open('rb')) as f:
        meta = json.loads(next(f))
        require(meta['meta']['format']['version'] == '3.1.0', 'Wrong format')
        for row in f:
            # Common case. Use the same encoding as the general application path.
            match = APP.fullmatch(row)
            if match:
                arg, fn, i = map(int, match.groups())
                require(i*32 == len(expr), 'Unexpected app index')
                expr.extend(sha256(b'app' + get(fn) + get(arg)).digest())
                continue
            obj = json.loads(row)
            if 'in' in obj:
                require(obj.pop('in') == len(names), 'Unexpected name index')
                (k, v), = obj.items()
                require(k in ('str', 'num'), 'Unknown name kind')
                names.append(names[v['pre']] + (v['str' if k == 'str' else 'i'],))
            elif 'il' in obj:
                require(obj.pop('il') == len(levels), 'Unexpected level index')
                (k, v), = obj.items()
                if k == 'param':
                    value = encode(names[v])
                elif k == 'succ':
                    value = levels[v]
                elif k in ('max', 'imax'):
                    a, b = v
                    value = levels[a] + levels[b]
                else:
                    raise ValueError('Unexpected level ' + k)
                levels.append(sha256(k.encode() + value).digest())
            elif 'ie' in obj:
                require(obj.pop('ie')*32 == len(expr), 'Unexpected expression index')
                (k, v), = obj.items()
                if k == 'app':
                    value = get(v['fn']) + get(v['arg'])
                elif k == 'const':
                    value = encode(names[v['name']]) + b''.join(levels[n] for n in v['us'])
                elif k in ('lam', 'forallE'):
                    value = get(v['type']) + get(v['body'])
                    if not alpha:
                        value += encode(v['binderInfo'])
                elif k == 'letE':
                    value = get(v['type']) + get(v['value']) + get(v['body']) + encode(v['nondep'])
                elif k == 'proj':
                    value = get(v['struct']) + encode([names[v['typeName']], v['idx']])
                elif k == 'sort':
                    value = levels[v]
                elif k in ('natVal', 'strVal', 'bvar'):
                    value = encode(v)
                else:
                    raise ValueError('Unexpected expression ' + k)
                expr.extend(sha256(k.encode() + value).digest())
            else:
                (k, v), = obj.items()
                require(k in KINDS, 'Unknown declaration ' + k)
                counts[k] += 1
                if k == 'inductive':
                    for field in ['types', 'ctors', 'recs']:
                        for d in v[field]:
                            declaration(d)
                        counts[field] += len(v[field])
                    name = v['types'][0]['name']
                else:
                    declaration(v)
                    name = v['name']
                key = encode(name)
                require(key not in blocks, 'Duplicate block')
                blocks[key] = sha256(encode(obj)).digest()
                fields[key] = (k, v.get('type'), v.get('value'))
                label = '.'.join(map(str, name))
                if label in WATCH:
                    watched[label] = (v['type'], v['value'])
    require(counts['thm'] > 0, 'Empty proof')
    h = sha256(encode(meta) + b'\n')
    for key in sorted(blocks):
        h.update(key + b'\t' + blocks[key] + b'\n')
    print(path.name, 'names', len(names)-1, 'levels', len(levels)-1, 'expressions', len(expr)//32)
    print('Blocks', len(blocks), dict(sorted(counts.items())))
    for name in sorted(watched):
        print(name, 'type', watched[name][0], 'value', watched[name][1])
    print('Manifest SHA-256', h.hexdigest(), flush=True)
    return meta, blocks, fields


def compare(a, b):
    meta, left, x = a
    other, right, y = b
    require(meta == other, 'Different export versions')
    diff = [key for key in left.keys() | right.keys() if left.get(key) != right.get(key)]
    if diff:
        counts = Counter()
        for i, name in enumerate(sorted(diff)):
            fields = ['metadata, membership or mutual block']
            if name in x and name in y:
                labels = ('kind', 'type', 'value')
                changed = [k for k, p, q in zip(labels, x[name], y[name]) if p != q]
                if changed:
                    fields = changed
            tag = x.get(name, y.get(name))[0]
            counts[(tag, ','.join(fields))] += 1
            if i < 100:
                print('Difference', tag, ','.join(fields), name.decode())
        print('Different blocks', len(diff), dict(counts))
        raise ValueError('Declaration comparison failed')
    print('PASS. All resolved declaration blocks agree in the selected mode.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('left', type=Path)
    parser.add_argument('right', type=Path, nargs='?')
    parser.add_argument('--alpha', action='store_true',
                        help='Also ignore the binderInfo annotations of lam and forallE')
    args = parser.parse_args()
    print('Ignoring binder labels' + (' and binderInfo' if args.alpha else ' only'))
    a = resolved(args.left, args.alpha)
    if args.right:
        compare(a, resolved(args.right, args.alpha))
