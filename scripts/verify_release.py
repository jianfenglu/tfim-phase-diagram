#!/usr/bin/env python3
"""Verify the source-only TFIM–CKG snapshot and rerun its endpoint checks."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs/verification"
SEALED = ["Drafts.K1","Drafts.K2","Drafts.K3","Drafts.K4Prime","Drafts.K5","Drafts.K6","Drafts.K8","Drafts.K9"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def run(*args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def module(path):
    return ".".join(Path(path).with_suffix("").parts)


def source_check(pdf):
    lock = (DOC / "SOURCE-TREE.tsv").read_text(encoding="utf-8").splitlines()
    files = {}
    for line in lock[1:]:
        path, sha = line.split("\t")
        file = ROOT / path
        if file.is_symlink() or not file.is_file():
            raise ValueError(f"missing or nonregular source: {path}")
        content = file.read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        if git_blob != sha or path in files:
            raise ValueError(f"source hash mismatch or duplicate path: {path}")
        files[path] = sha
    library = sorted(module(p) for p in files if p == "TFIMCKG.lean" or p.startswith("TFIMCKG/"))
    if len(library) != 2321 or sorted(module(p) for p in files if p.startswith("Drafts/")) != SEALED:
        raise ValueError("unexpected Lean source inventory")
    actual = {"TFIMCKG.lean"}
    for folder in ("TFIMCKG", "Drafts"):
        actual.update(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).rglob("*.lean"))
    if actual != {p for p in files if p.endswith(".lean")}:
        raise ValueError("unexpected .lean files, including any unsealed draft")
    if pdf:
        pin = json.loads((DOC / "manuscript.json").read_text(encoding="utf-8"))
        if hashlib.sha256(pdf.read_bytes()).hexdigest() != pin["pdf_sha256"]:
            raise ValueError("PDF does not match the December 22 byte pin")
    print("SOURCE SNAPSHOT PASS: 2321 library files, 8 sealed endpoints, 3 dependency pins")
    return library


def main():
    args = argparse.ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--source-only", action="store_true")
    mode.add_argument("--full", action="store_true")
    args.add_argument("--pdf", type=Path)
    opt = args.parse_args()
    library = source_check(opt.pdf)
    if opt.source_only:
        return
    if opt.full:
        for start in range(0, len(library), 200):
            run("lake", "build", *("+" + m + ":olean" for m in library[start:start + 200]))
    else:
        run("lake", "build")
    for m in SEALED:
        path = Path(*m.split(".")).with_suffix(".lean")
        imports = re.findall(r"^public import (TFIMCKG\.\S+)$",
                             (ROOT / path).read_text(encoding="utf-8"), re.MULTILINE)
        if not imports:
            raise ValueError(f"missing provider imports for {m}")
        run("lake", "build", *imports)
        obj = ROOT / ".lake/build/lib/lean" / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        run("lake", "env", "lean", "-o", str(obj), str(path))
    run("lake", "build", "TFIMCKG.NewResults.Rods.Characterization")
    expected = [n for n, _ in AXIOMS.findall((DOC / "VerifiedEndpoints.txt").read_text(encoding="utf-8"))]
    if len(expected) != 17:
        raise ValueError("unexpected endpoint inventory")
    with tempfile.TemporaryDirectory(prefix="tfim-release-audit-") as temp:
        work = Path(temp)
        probe = work / "VerifyEndpoints.lean"
        probe.write_text("\n".join(["import TFIMCKG", *("import " + m for m in SEALED),
                                    "import TFIMCKG.NewResults.Rods.Characterization",
                                    *("#print axioms " + n for n in expected)]) + "\n", encoding="utf-8")
        report = run("lake", "env", "lean", str(probe), capture=True)
        print(report, end="")
        checks = AXIOMS.findall(report)
        if [n for n, _ in checks] != expected:
            raise ValueError("missing or unexpected endpoint axiom reports")
        if any(({x.strip() for x in deps.split(",")} - ALLOWED) for _, deps in checks):
            raise ValueError("nonstandard axiom found")
        if opt.full:
            closure = work / "VerifyClosure.lean"
            closure.write_bytes((DOC / "ReleaseClosure.lean.txt").read_bytes())
            run("lake", "env", "lean", "--run", str(closure), *library, *SEALED)
            run("lake", "env", "leanchecker", "--verbose", *SEALED)
    print("ENDPOINT AUDIT PASS")


if __name__ == "__main__":
    main()
