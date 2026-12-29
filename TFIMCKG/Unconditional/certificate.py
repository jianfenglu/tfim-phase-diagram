"""Export the reader's theorem with its proofs. Check the export without project imports."""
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
READER = "TFIMCKG.Reader.square"
MAIN = "TFIMCKG.tfim_mixing_2d"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINS = {
    "ExportAll.lean.txt": "b331ee97f3e5339c0c4a5a0140a335c96a353fa7edf7c7cc9ab55306511b173e",
    "Sources.sha256": "2366ca74f314c1d10f0b46885a0cbdcc885163e2ff1d4acf2587cfb60ae1ecee",
    "verify.py": "937ec23ea047c3488398aeecc4bf789ac3d578ae38d64d3174d671a7470a1a60",
    "Manuscript.lean.txt": "40da269838ed67ac3af8b93c4777da81b506738b3458bdd7205bffdb2285a013",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def inspect_export(path, inventory=None):
    """Inspect the two named proofs, requested roots and allowed axioms in Lean 4.35 NDJSON."""
    names = {0: ()}
    axioms = []
    proofs = set()
    exported = set()
    digest = hashlib.sha256()
    last = None
    with path.open("rb") as src:
        for row in src:
            digest.update(row)
            last = row
            if row.startswith(b'{"in":'):
                item = json.loads(row)
                part = item.get("str", item.get("num"))
                component = part.get("str", part.get("i"))
                names[item["in"]] = names[part["pre"]] + (component,)
            elif row.startswith(b'{"axiom":'):
                item = json.loads(row)["axiom"]
                require(not item["isUnsafe"], "Unexpected unsafe axiom")
                axioms.append(names[item["name"]])
            elif row.startswith((b'{"thm":', b'{"def":', b'{"opaque":')):
                kind, item = next(iter(json.loads(row).items()))
                require("value" in item, "Missing proof or definition")
                require(not item.get("isUnsafe") and item.get("safety", "safe") == "safe",
                        "Unexpected non-total declaration")
                name = names[item["name"]]
                exported.add(name)
                if kind == "thm":
                    proofs.add(name)
            elif row.startswith(b'{"inductive":'):
                group = json.loads(row)["inductive"]
                for part in ("types", "ctors", "recs"):
                    for item in group[part]:
                        require(not item["isUnsafe"], "Unexpected unsafe inductive")
                        exported.add(names[item["name"]])
    main = tuple(MAIN.split("."))
    root = tuple(READER.split("."))
    require({main, root} <= proofs, "Missing main theorem or reader proof")
    require(last and names[json.loads(last)["thm"]["name"]] == root, "Wrong export root")
    require(set(axioms) == {tuple(a.split(".")) for a in AXIOMS} and len(axioms) == 3,
            f"Unexpected axioms {axioms}")
    if inventory:
        expected = {tuple(json.loads(line)) for line in inventory.read_text().splitlines()}
        require(len(expected) == 27395 and {main, root} <= expected, "Wrong root inventory")
        require(expected <= exported, f"Missing declarations {list(expected - exported)[:4]}")
        print(f"Verified all {len(expected)} requested roots in the export", flush=True)
    print("Export contains both proofs. Axioms", sorted(AXIOMS), flush=True)
    print("SHA-256", digest.hexdigest(), path.name, flush=True)


def export_all(audit, sources, standalone, temp, env, path, inventory):
    """Use the toolchain exporter directly to handle private names and command length limits."""
    modules = [audit["module"](p) for p in sources]
    print(f"Building {len(modules)} library modules and {len(standalone)} standalone proofs",
          flush=True)
    for start in range(0, len(modules), 300):
        audit["lake"]("build", *["+" + m + ":olean" for m in modules[start:start + 300]])
    for source in standalone:
        dest = ROOT / ".lake/build/lib/lean" / source.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        audit["lake"]("env", "lean", "-o", dest, source)
        modules.append(audit["module"](source))
    module_list = temp / "modules.txt"
    module_list.write_text("\n".join(modules) + "\n")
    driver = temp / "ExportAll.lean"
    driver.write_bytes((HERE / "ExportAll.lean.txt").read_bytes())
    code = driver.with_suffix(".c")
    exe = driver.with_suffix(".exe" if os.name == "nt" else "")
    audit["lake"]("env", "lean", "-R", temp, "-c", code, driver)
    audit["lake"]("env", "leanc", "-o", exe, code, "-lLeanExport")
    with path.open("xb") as target:
        subprocess.run(["lake", "env", exe, module_list, inventory], env=env,
                       stdout=target, check=True)


def build_export(out, temp, full):
    for name, expected in PINS.items():
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == expected,
                f"Changed input {name}")
    audit = runpy.run_path(str(HERE / "verify.py"))
    sources, standalone, _ = audit["source_check"](True)
    audit["lake"]("build", "+" + audit["ENTRY"] + ":olean")
    source = temp / "Manuscript.lean"
    source.write_bytes((HERE / "Manuscript.lean.txt").read_bytes())
    report = audit["lake"]("env", "lean", "-R", temp, "-o", source.with_suffix(".olean"), source)
    print(report, end="")
    audit["check_names"](report, [MAIN, READER])
    require(not re.search(r"\b(warning|error):", report), "Reader diagnostics")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(temp), env.get("LEAN_PATH")]))
    path = out / "Square.ndjson"
    print("Exporting the proof and its dependencies", flush=True)
    inventory = None
    if full:
        inventory = out / "targets.txt"
        export_all(audit, sources, standalone, temp, env, path, inventory)
    else:
        with path.open("xb") as target:
            subprocess.run(["lake", "env", "leanexport", "Manuscript", "--", READER],
                           env=env, stdout=target, check=True)
    inspect_export(path, inventory)
    config = {
        "export_file_path": path.name,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "pp_declars": [MAIN, READER],
        "pp_options": {"proofs": False, "width": 100},
        "pp_to_stdout": True,
    }
    (out / "check.json").write_text(json.dumps(config, indent=2) + "\n")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Keep the certificate in this new directory")
    parser.add_argument("--nanoda", action="store_true", help="Also check using nanoda_bin")
    parser.add_argument("--full", action="store_true",
                        help="Also export every total project declaration, including private names")
    args = parser.parse_args()
    keep = args.out.resolve() if args.out else None
    os.chdir(ROOT)
    with TemporaryDirectory() as folder:
        temp = Path(folder).resolve()
        out = keep or (temp / "certificate")
        out.mkdir()
        path = build_export(out, temp, args.full)
        print("Replaying the exported proof in the Lean kernel", flush=True)
        subprocess.run(["lake", "env", "leanchecker", "--from-export", str(path)], check=True)
        if args.nanoda:
            print("Checking the same file with Nanoda", flush=True)
            tool = subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                           text=True).strip()
            exe = Path(tool) / "bin" / ("nanoda_bin.exe" if os.name == "nt" else "nanoda_bin")
            cmd = str(exe) if exe.is_file() else "nanoda_bin"
            result = subprocess.run([cmd, "check.json"], cwd=out, check=True,
                                    stdout=subprocess.PIPE, text=True)
            print(result.stdout, end="")
            require(all(name in result.stdout for name in [MAIN, READER]),
                    "Missing theorem in external report")
            require(re.search(r"Checked [1-9][0-9]* declarations with no errors", result.stdout),
                    "Missing clean external report")
        print("CERTIFICATE PASSED", flush=True)


if __name__ == "__main__":
    main()
