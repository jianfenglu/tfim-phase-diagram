"""Compare two Lean 4.35 exports in declaration order, resolving names and binder spelling.

Run proof checkers on both files first. This is a structural comparison for
Lean export format 3.1.0, not a proof checker or a test of definitional equality.
"""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import zip_longest
import json
from pathlib import Path

DECLS = {"def", "thm", "opaque", "axiom", "quot", "inductive"}
BINDERS = {"lam", "forallE", "letE"}


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def open_input(path):
    return gzip.open(path, "rb") if path.suffix == ".gz" else path.open("rb")


def render(name):
    return ".".join(map(str, name))


def non_names(stream, table):
    for line in stream:
        if not line.startswith(b'{"in":'):
            yield line
            continue
        row = json.loads(line)
        kind = "str" if "str" in row else "num"
        part = row[kind]
        require(row["in"] == len(table) and 0 <= part["pre"] < len(table),
                "Unexpected name index")
        table.append(table[part["pre"]] + (part["str" if kind == "str" else "i"],))


def decode(raw, table):
    row = json.loads(raw)
    tag, = row.keys() - {"ie", "il"}
    data = row[tag]
    if tag == "param":
        row[tag] = table[data]
    elif tag in BINDERS or tag == "const":
        data["name"] = table[data["name"]]
    elif tag == "proj":
        data["typeName"] = table[data["typeName"]]
    elif tag in DECLS:
        entries = [data] if tag != "inductive" else data["types"] + data["ctors"] + data["recs"]
        for item in entries:
            for k in ["name", "induct"]:
                if k in item:
                    item[k] = table[item[k]]
            for k in ["levelParams", "all", "ctors"]:
                if k in item:
                    item[k] = [table[n] for n in item[k]]
            for rule in item.get("rules", []):
                rule["ctor"] = table[rule["ctor"]]
    return tag, row


def structural_digest(path):
    """SHA-256 of sorted compact JSON lines, resolving names and dropping binder labels."""
    result = hashlib.sha256()

    def add(row):
        data = json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        result.update(data.encode("utf-8"))
        result.update(b"\n")

    names = [()]
    count = 0
    with open_input(path) as stream:
        meta = json.loads(next(stream))
        require(meta["meta"]["format"]["version"] == "3.1.0", "Unexpected export format")
        add(meta)
        for raw in non_names(stream, names):
            kind, row = decode(raw, names)
            if kind in BINDERS:
                del row[kind]["name"]
            if kind == "thm":
                count += 1
            add(row)
    require(count > 0, "No theorem records")
    return result.hexdigest()


def compare(left, right):
    a, b = [()], [()]
    renames, declarations = Counter(), Counter()
    pending = 0
    with open_input(left) as first, open_input(right) as second:
        x, y = json.loads(next(first)), json.loads(next(second))
        require(x == y and x["meta"]["format"]["version"] == "3.1.0", "Exporter mismatch")
        pairs = zip_longest(non_names(first, a), non_names(second, b))
        for i, (l, r) in enumerate(pairs, start=1):
            require(l is not None and r is not None, f"Length mismatch at non-name record {i}")
            # These fields cover every name reference outside the intern table
            # in LeanExport.Basic.lean v4.35.0. All declaration blocks have names.
            if l == r and b'"name":' not in l and b'"typeName":' not in l and b'"param":' not in l:
                continue
            k, x = decode(l, a)
            j, y = decode(r, b)
            require(k == j, f"Different record tags at {i}: {k} and {j}")
            if k in BINDERS and x[k]["name"] != y[k]["name"]:
                # Lean bound variables use de Bruijn indices. Keep the domain,
                # body, binder information, values and expression indices.
                x[k]["name"] = y[k]["name"]
                renames[k] += 1
                pending += 1
            require(x == y, f"Different {k} data at non-name record {i}")
            if k in DECLS:
                declarations[k] += 1
                if pending:
                    name = x[k]["types"][0]["name"] if k == "inductive" else x[k]["name"]
                    print("Following declaration", render(name), "renamed binders", pending)
                    pending = 0
    require(declarations["thm"] > 0 and pending == 0, "No theorems or trailing declarations")
    print("Name table sizes", len(a) - 1, len(b) - 1)
    print("Declaration records", dict(declarations))
    print("Binder name differences", dict(renames))
    print("PASS. Declaration contents, expression indices and proof terms agree modulo binder names.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path, nargs="?")
    parser.add_argument("--digest", action="store_true",
                        help="Hash one export after resolving names and dropping binder labels")
    args = parser.parse_args()
    if args.digest:
        if args.right is not None:
            parser.error("Use one input file with --digest")
        print(structural_digest(args.left), args.left.name)
    else:
        if args.right is None:
            parser.error("Provide two exports to compare, or --digest with one export")
        compare(args.left, args.right)
