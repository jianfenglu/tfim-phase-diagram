"""Reproduce the 2D theorem audit using Python 3 and the pinned Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = "TFIMCKG.Unconditional.Correspondence.Square"
THEOREM = "TFIMCKG.tfim_mixing_2d"
CHECKS = [
    THEOREM, "TFIMCKG.subcriticalSharpness", "TFIMCKG.finiteIsingDSS",
    "TFIMCKG.finiteIsingGHS", "TFIMCKG.qubitProductGross",
    "TFIMCKG.entropyFlowCDLSinglePairBound_exists", "TFIMCKG.tfim_ordered_slowdown",
    "TFIMCKG.tfim_critical_polynomial_rates_proof",
    "TFIMCKG.rodHeatBathGap_eq_sInf_memLp",
    "TFIMCKG.rodHeatBathGap_mul_variance_le",
    "TFIMCKG.rodMarkedMeasure_map_rightRead", "TFIMCKG.rodRightRead_ae_regular",
    "TFIMCKG.rodMeasure_eq_rightGibbsWeight",
    "TFIMCKG.rodBareLaw_eq_poissonBridge", "TFIMCKG.rodReference_eq_pi",
    "TFIMCKG.rodMeasure_eq_productGibbsWeight", "TFIMCKG.integral_exp_rodRightAction",
    "TFIMCKG.rodMeasure_eq_rightDensity",
    "TFIMCKG.rodUpdateIntegral_one_pos", "TFIMCKG.rod_condExp_eq_neighbor",
    "TFIMCKG.rodHeatBathGenerator_eq_neighbor", "TFIMCKG.rodDirichlet_eq_neighbor",
    "TFIMCKG.rodHeatBathGap_eq_neighbor",
    "TFIMCKG.hamiltonian_eq_pauli_sum", "TFIMCKG.bohrMultiplier_tanh_eigenmatrix",
    "TFIMCKG.integrable_gaussianJump_time", "TFIMCKG.gaussianJump_eq_fourier",
    "TFIMCKG.tfimGaussianGenerator_integrable", "TFIMCKG.tfimGaussianGenerator_eq_physical",
    "TFIMCKG.gaussianParentForm_eq_hs_energy", "TFIMCKG.gaussianParentForm_kmsSandwich",
    "TFIMCKG.gaussianHeisenberg_kms_rayleigh", "TFIMCKG.tfimGaussianKMSGap_isLeast_parent",
    "TFIMCKG.tfimGaussianKMSGap_variational", "TFIMCKG.pauliProposals_sum_adjoint_mul",
    "TFIMCKG.normalizedPauliProposals_sum_adjoint_mul",
    "TFIMCKG.gaussianRateOperator_normalizedPauli", "TFIMCKG.gaussianCoherent_normalizedPauli",
    "TFIMCKG.gaussianGenerator_normalizedPauli", "TFIMCKG.gaussianStateEvolution_normalizedPauli",
    "TFIMCKG.ofReal_exteriorEntropyClosed", "TFIMCKG.continuousOn_exteriorEntropyClosed",
    "TFIMCKG.exteriorEntropyClosed_nonneg", "TFIMCKG.ofReal_gaussianEntropyProduction",
    "TFIMCKG.gaussianEntropyProduction_hasDerivWithinAt",
    "TFIMCKG.gaussian_MLSI_iff_closedEntropy_decay",
    "TFIMCKG.tfim_pure_slow_mode",
    "TFIMCKG.FaithfulDensityMatrix.smul_one_le_iff_of_isLeast",
    "TFIMCKG.tfim_gibbs_minimum",
    "TFIMCKG.exteriorEntropyClosed_gibbs_le_log_card_add_two_norm",
] + ["TFIMCKG.Mixing." + name for name in (
    "mixingTime_eq_inf_sup", "timeSet_nonempty", "matrixTraceNorm_eq_trace_sqrt",
    "mixingTime_eq_schatten", "criticalCoupling_eq_limits", "disorderedMLSI",
    "rapidMixing", "criticalSlowdown", "criticalMixing", "orderedSlowdown",
    "exponentialUpper", "rodGap", "rodComparison", "disorderedClosedEntropy",
    "criticalGap", "orderedGap", "criticalRates", "exponentialRates",
    "normalizedPauli_timeSet_nonempty", "normalizedPauli_mixingTime", "optimalMLSI",
    "optimalMLSI_le", "optimalMLSI_exp", "disorderedOptimal", "criticalOptimal",
    "exponentialOptimal", "criticalOptimalUpper", "orderedOptimalUpper", "criticalOptimalBoth",
    "orderedOptimalBoth",
    "entropy_le_opNorm", "entropy_le_volume", "mixingTime_le_of_MLSI",
    "log_two_div_gap_le_mixingTime", "conversions_of_spectral_floor", "conversions_at_gibbs_minimum",
    "mixingTime_le_optimal_opNorm", "mixingTime_le_optimal_volume", "compact_states",
    "max_distance", "mixed_mono_time", "closed_times",
    "first_mixing_time", "times_eq_closed_ray", "mixingTime_antitoneOn",
)]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def lake(*args, extra_path=None):
    env = os.environ.copy()
    if "leanchecker" in args:
        env["LEAN_NUM_THREADS"] = str(min(3, int(env.get("LEAN_NUM_THREADS", "3"))))
    if extra_path is not None:
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(extra_path), env.get("LEAN_PATH")]))
    cmd = ["lake", *map(str, args)]
    result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if result.returncode:
        print(result.stdout, end="")
        raise SystemExit(f"Command failed ({result.returncode}): {' '.join(cmd[:6])}")
    return result.stdout


def module(path):
    return ".".join(path.with_suffix("").parts)


def pinned_sources(sources):
    checks = list(HERE.glob("Check*.lean.txt"))
    fixed = [Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"),
             Path("docs/frozen-anchors.json"), Path("scripts/AuditPhaseEndpoints.lean"),
             Path(__file__).resolve()]
    paths = {p.resolve().relative_to(ROOT).as_posix() for p in [*sources, *fixed, *checks]}
    rows = (HERE / "Sources.sha256").read_text().splitlines()
    entries = [line.split("  ", 1) for line in rows]
    require(all(len(e) == 2 and re.fullmatch("[0-9a-f]{64}", e[0]) for e in entries),
            "Malformed source inventory")
    locked = {name: digest for digest, name in entries}
    require(len(rows) == len(locked) and paths == set(locked),
            f"Source inventory changed: {sorted(paths ^ set(locked))}")
    for name, digest in locked.items():
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest,
                f"Pinned source changed: {name}")
    print(f"Verified {len(locked)} pinned inputs, including {len(sources)} project sources",
          flush=True)


def source_check(pinned):
    version = (ROOT / "lean-toolchain").read_text().strip()
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in lock["packages"] if p["name"] == "mathlib")
    require(version == "leanprover/lean4:v4.35.0", "Toolchain pin changed")
    require(mathlib["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679", "Mathlib pin changed")
    print(version, "Mathlib", mathlib["rev"], flush=True)
    sources = [Path("TFIMCKG.lean"), *sorted(Path("TFIMCKG").rglob("*.lean"))]
    manifest = json.loads(Path("docs/frozen-anchors.json").read_text())["anchors"]
    require(len(manifest) == 10 and all(a["state"] == "SEALED" for a in manifest),
            "Unexpected frozen declaration inventory")
    standalone = [Path(a["path"]) for a in manifest if a["kind"] == "theorem"]
    require(len(standalone) == 9 and set(standalone) == set(Path("Drafts").rglob("*.lean")),
            "Standalone theorem list differs from the manifest")
    if pinned:
        pinned_sources(sources + standalone)
    for path in sources + standalone:
        if re.search(r"(?m)^\s*(?:public\s+)?import\s+Drafts(?:\.|\s|$)", path.read_text()):
            raise SystemExit(f"Unexpected standalone import in {path}")
    # The dated records pin the proof sources, independently of their cached oleans.
    hashes = {}
    for stage in HERE.glob("Stage*.txt"):
        for h, filename in re.findall(r"(?m)^([0-9a-f]{64})  (\S+\.lean)$", stage.read_text()):
            require(hashes.setdefault(filename, h) == h, f"Conflicting records for {filename}")
    for path in [*HERE.rglob("*.lean"), ROOT / "Drafts/K4.lean",
                 ROOT / "TFIMCKG/NewResults/Providers/K4.lean"]:
        name = path.relative_to(ROOT).as_posix()
        require(hashes.get(name) == hashlib.sha256(path.read_bytes()).hexdigest(),
                f"Missing or mismatched proof digest for {name}")
    for name, h in hashes.items():
        require(Path(name).is_file() and hashlib.sha256(Path(name).read_bytes()).hexdigest() == h,
                f"Missing or mismatched source {name}")
    print(f"Checked {len(hashes)} proof digests and {len(manifest)} sealed entries", flush=True)
    return sources, standalone, manifest


def scan(temp, modules, mode):
    inventory = temp / (mode + ".txt")
    inventory.write_text("\n".join(modules) + "\n")
    check = temp / "CheckClosure.lean"
    check.write_bytes((HERE / "CheckClosure.lean.txt").read_bytes())
    output = lake("env", "lean", "--run", check, mode, inventory)
    print(output, end="", flush=True)
    require("CLOSURE SCAN PASSED" in output, "Missing dependency scan result")


def check_names(output, names):
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    require([x for x, _ in rows] == names, "Missing or unexpected declaration report")
    for name, row in rows:
        other = {s.strip() for s in row.split(",")} - ALLOWED
        require(not other, f"Unexpected axioms in {name}: {other}")
    print(f"Verified {len(rows)} axiom reports", flush=True)


def tests(temp, name, expected):
    probe = temp / (name + ".lean")
    source = (HERE / (name + ".lean.txt")).read_text()
    probe.write_text(source)
    diagnostics = lake("env", "lean", probe)
    require(not diagnostics.strip(), f"Diagnostics in {name}: {diagnostics}")
    count = len(re.findall(r"^example\b", source, re.MULTILINE))
    require(count == expected, f"Unexpected number of tests in {name}")
    print(f"{name} passed ({count} examples)", flush=True)


def run(temp, full, fresh, each, pinned):
    sources, standalone, manifest = source_check(pinned)
    modules = [module(p) for p in sources]
    production = [m for m in modules if m.startswith("TFIMCKG.Unconditional.")]
    require(ENTRY in production, "Missing production entry point")
    targets = modules if full else production
    print(f"Building {len(targets)} target(s) and dependencies", flush=True)
    for start in range(0, len(targets), 300):
        batch = targets[start:start + 300]
        output = lake("build", *["+" + name + ":olean" for name in batch])
        for line in output.splitlines():
            if line.startswith(("warning: TFIMCKG/Unconditional/", "warning: Drafts/K4.lean")):
                print(line)
    for name, count in [("CheckStatements", 31), ("CheckTrajectory", 21),
                        ("CheckSampler", 34), ("CheckConversions", 42)]:
        tests(temp, name, count)
    trace = temp / "CheckDependencies.lean"
    trace.write_bytes((HERE / "CheckDependencies.lean.txt").read_bytes())
    output = lake("env", "lean", "--run", trace)
    print(output, end="", flush=True)
    require("THEOREM DEPENDENCIES PASSED" in output.splitlines(), "Missing theorem trace")
    scan(temp, production, "production")

    names = list(CHECKS)
    replay = ["TFIMCKG.Unconditional", "TFIMCKG.NewResults.Providers.K4"]
    if full:
        print("Compiling the nine standalone seals", flush=True)
        for source in standalone:
            dest = ROOT / ".lake/build/lib/lean" / source.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print(lake("env", "lean", "-o", dest, source), end="")
            modules.append(module(source))
        tests(temp, "CheckSeals", 9)
        legacy = Path("scripts/AuditPhaseEndpoints.lean").read_text()
        previous = re.findall(r"^#print axioms (\S+)$", legacy, re.MULTILINE)
        require(len(previous) == 7, "Unexpected legacy audit")
        names += previous + [a["export"] for a in manifest]
        names.append("TFIMCKG.rodHeatBathGap_characterization")
        scan(temp, modules, "full")
        replay.append("Drafts")
        if each:
            replay = ["TFIMCKG", "Drafts"]

    # The aggregate exists only in this temporary directory. It cannot become
    # a production dependency. In full mode it imports every inventoried module.
    aggregate = temp / "VerifiedSquare.lean"
    imports = modules if full else production
    lines = ["import " + m for m in imports]
    lines += ["", "#check " + THEOREM, "#check TFIMCKG.Mixing.mixingTime_eq_schatten"]
    lines += ["#print axioms " + name for name in names]
    aggregate.write_text("\n".join(lines) + "\n")
    output = lake("env", "lean", "-R", temp, "-o", aggregate.with_suffix(".olean"), aggregate)
    print(output, end="")
    check_names(output, names)
    expected = {m for m in modules if any(m == x or m.startswith(x + ".") for x in replay)}
    print(f"Replaying {len(expected)} individual modules from imports", flush=True)
    output = lake("env", "leanchecker", "--verbose", *replay)
    actual = set(re.findall(r"^replaying (\S+)$", output, re.MULTILINE))
    require(actual == expected, f"Unexpected kernel replay inventory: {sorted(actual ^ expected)}")
    print(f"Replayed {len(actual)} modules from imports", flush=True)
    if fresh:
        print("Replaying the aggregate and all its imports from an empty environment", flush=True)
        output = lake("env", "leanchecker", "--verbose", "--fresh", "VerifiedSquare",
                      extra_path=temp)
        print(output, end="")
        require("replaying VerifiedSquare with --fresh" in output.splitlines(),
                "No fresh kernel replay of the aggregate was reported")
    print("VERIFICATION PASSED", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="Include all project sources, nine standalone seals and earlier endpoints")
    parser.add_argument("--fresh", action="store_true",
                        help="Also replay every declaration in the aggregate from an empty environment")
    parser.add_argument("--pinned", action="store_true",
                        help="Check the complete source, build and test inventory for this revision")
    parser.add_argument("--each", action="store_true",
                        help="In full mode, also replay every legacy module individually")
    options = parser.parse_args()
    if options.each and not options.full:
        parser.error("--each needs --full")
    os.chdir(ROOT)
    with TemporaryDirectory() as tmp:
        run(Path(tmp).resolve(), options.full, options.fresh, options.each, options.pinned)
