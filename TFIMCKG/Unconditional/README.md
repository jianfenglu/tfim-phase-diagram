# The 2D TFIM mixing theorem in Lean

**2026-12-28 · Stage 20 · Lean, Nanoda and Lean4Lean checked the five square-lattice bounds.** [TFIMCKG.tfim_mixing_2d](Mixing/Main.lean) combines the five statements into one theorem with no literature hypotheses. The result is [arXiv:2612.38475v1, Theorem 1.1](https://arxiv.org/abs/2612.38475v1), restricted to the two-dimensional square with free or periodic boundaries.

## Reproduce the verification

Use the pinned Lean toolchain, Lake and Python 3. Run these commands from the repository root.

```sh
lake exe cache get
python3 -B TFIMCKG/Unconditional/verify.py --pinned --full --fresh
```

[The script](verify.py) builds all project modules in full mode. It checks the proof hashes, independent manuscript examples, separate theorem seals and reported axioms. The [dependency trace](CheckDependencies.lean.txt) follows references in the actual proof bodies starting from the five bounds. The [closure scan](CheckClosure.lean.txt) covers internal names and follows the dependencies of every project declaration. The final step replays the aggregate including all of its imports in an empty kernel environment.

The `--pinned` option checks [2,467 input hashes](Sources.sha256), including the toolchain, lockfile, audit driver and every project Lean source. Full mode also runs [nine tests on the standalone theorems](CheckSeals.lean.txt). Add `--each` to replay every legacy module individually as well. This takes substantially longer. For a shorter test omit all options.

To import all identifications together use `import TFIMCKG.Unconditional.Correspondence.Square`. For the bounds alone use `import TFIMCKG.Unconditional.Mixing.Main`.

## Stage 20 · A statement independent of the TFIM definitions

[Read the statement](MathlibStatement.lean.txt), then [read the proof](Explicit.lean.txt). The two files have separate roles. The statement imports six mathlib modules. It defines the proposition `TFIMCKG.Reader.paper` with all definitions in its body. It can be elaborated without the project on the Lean search path. The proof imports that proposition and [the earlier reader theorem](Manuscript.lean.txt).

```lean
theorem TFIMCKG.Reader.explicitSquare : TFIMCKG.Reader.paper
```

This theorem has no parameters. Expand `paper` to see the quantifiers over the physical data and their sign and phase restrictions. The [verification record](Stage20.txt) pins both the theorem type and the value of this proposition.

| Lines in [the proposition](MathlibStatement.lean.txt) | What to check |
| --- | --- |
| 28–40 | The sites are pairs of coordinates in `Fin L`. Spin configurations form the basis of the matrix space. The three Pauli matrices are given by their entries. |
| 41–53 | A Boolean chooses free or periodic boundaries. The image of the adjacent pairs as sets counts a bond once. The diagonal term is the ZZ interaction and the field term flips each spin. |
| 54–67 | The inner limit is in the volume of free centered boxes. The outer limit takes the positive longitudinal field down to zero. Both converge. The ordered set is inhabited and has a positive greatest lower bound. |
| 68–88 | A Hermiticity proof gives an energy basis. The Gaussian integral fixes a unique continuous linear generator on all matrices. |
| 89–98 | The same generator is exponentiated. The input ranges over every positive semidefinite trace-one matrix. The worst distance is attained and the infimum of qualifying times is a minimum at each positive tolerance and size. |
| 99–108 | The five estimates have uniform constants for both boundary conditions and all applicable sizes and tolerances. |

The [two tests](ExplicitTests.lean.txt) apply the theorem with no extra hypotheses and extract a physical initial state at criticality on the first allowed square of side eight. Its distance from the Gibbs state exceeds one quarter. This works for both boundaries and includes zero transverse field.

From the repository root run

```sh
python3 -B TFIMCKG/Unconditional/statement.py --fresh --out explicit-proof
```

The [script](statement.py) first elaborates the statement with only the toolchain and dependency directories available. Before loading the TFIM proof it exports the proposition and its dependencies. After checking the proof it verifies that the complete export starts with exactly those bytes. It also checks that the last theorem has this proposition as its type. The Lean kernel, Nanoda and Lean4Lean check the proof terms. See [Nanoda’s rendering of the independent proposition](NanodaPaper.txt). Nanoda uses full printing on the definition because its option to omit proof details failed while rendering the dependent local definitions. The three-axiom policy is the same in both runs.

Use an unused output directory. Omitting `--out` skips export and the portable checkers. Omitting `--fresh` skips replay of the whole import closure. For the alternative export order used to share a prefix with Stage 19, add `--reader-first` together with `--out`. In that order the script checks the entire reader export as the prefix. The two orders encode the same theorem with different indices.

The statement and proof are supplementary checks, kept outside the production imports. Save the `.lean.txt` inputs as `.lean` files to use them directly. The script does this in a temporary folder.

### Compare the two export orders

Run the direct command above and then the following two commands from the checkout root. Both output directories must be new when you create them.

```sh
python3 -B TFIMCKG/Unconditional/statement.py --reader-first --out reader-proof
python3 -B TFIMCKG/Unconditional/compare_roots.py --alpha explicit-proof/Square.ndjson reader-proof/Square.ndjson
```

[The comparison program](compare_roots.py) resolves the name, universe and expression indices, computes a SHA-256 digest for each declaration block and compares the blocks by name. It retains bound-variable indices, binder types, bodies, values and universe arguments. It keeps the order within mutual inductive blocks. The proof checkers run separately on the actual files.

With only the binder names omitted, the four declarations `tfim_mixing_2d`, `Reader.square`, `Reader.paper` and `Reader.explicitSquare` already agree, including their values. On the two recorded exports 67 other blocks differ in binder annotations. Omitting `--alpha` makes the command report these differences and exit with a failure. Lean’s `Expr.eqv` ignores both binder names and annotations, as documented in `Lean/Expr.lean`. LeanExport uses this equality for its expression table, so the first occurrence of an expression can determine the annotations saved for later occurrences. The `--alpha` option also omits `binderInfo` on lambdas and universal quantifiers. With that convention all 95,699 blocks agree. [The record](Stage20.txt) gives the individual and combined digests.

### Check that changes to the formula are detectable

For optional transcription tests use

```sh
python3 -B TFIMCKG/Unconditional/sensitivity.py
```

[The tests](sensitivity.py) keep the compiled proof fixed. First they recompile the original proposition independently and check that the two values match. They then change one feature of the formula at a time in temporary files. Each of the 18 alternatives must compile. The [comparison](PaperDiff.lean.txt) reads the actual definition values from the modules and checks them using Lean’s `Expr.eqv`. All variants have the same declaration name and type `Prop`. Comparing only that name and type would miss the changed mathematical content.

In two cases the test also asks the kernel to replay the original proof with the changed definition. Reversing the order of the two limits and reducing the lower critical cutoff from eight to one both give a type mismatch in `TFIMCKG.Reader.explicitSquare`. The original proof must pass again at the end. These checks test sensitivity to transcription errors. They say nothing about whether a different proof could establish an alternative claim.

## Stage 19 · Rebuilding and checking the proof independently

The [verification record](Stage19.txt) covers a separate build of all 2,445 production modules with an initially empty project build directory. The dependency checkout matched the nine revisions in the Lake manifest. The full audit also compiled nine standalone proofs, ran 137 examples, checked 113 named axiom reports, and replayed the aggregate with all its imports in an empty Lean kernel environment. The clean checkout also passed individual kernel replay of every one of the 2,454 modules with `--each`.

[The reader’s theorem](Manuscript.lean.txt) states the five bounds using the physical Hamiltonian, Pauli proposals, Gaussian integral, Gibbs trace, nested limits and worst-case trace criterion. It takes only the signs of the two couplings as outer hypotheses. [The crosswalk](../../docs/CURRENT-2D.md) locates the manuscript formulas and explains how the rate estimates give the five conclusions.

The reviewer names in the stage records identify separate Codex agents. Their job was to look for mismatches between the manuscript and the formal statements. Lean and the independent checkers verify the proof terms for those formal statements.

[The certificate script](certificate.py) writes proof terms and all their dependencies in Lean 4.35's export format. It verifies the source pins and checks both named proofs and the exact axiom list in the export. It runs the Lean kernel on the exported data. With `--nanoda` it also runs Nanoda with an allow-list of exactly three axioms. Use a new output directory in each command or omit `--out` to work in temporary storage.

```sh
python3 -B TFIMCKG/Unconditional/certificate.py --out square-proof --nanoda
python3 -B TFIMCKG/Unconditional/certificate.py --out library-proof --nanoda --full
```

The ordinary export covers the reader’s proof and its dependencies. The second command uses [ExportAll](ExportAll.lean.txt) to include every total declaration from the library and all nine standalone proofs. The exporter passes 27,394 project names and the reader’s theorem. The script checks every requested name against the file, including private names. The full source scan also verifies the 45 compiler-generated executable companions to total recursive definitions. None of those partial executable companions is a dependency of a total proof.

| Export | Raw bytes | Declarations checked by Nanoda |
| --- | ---: | ---: |
| Reader and dependencies | 1,196,723,310 | 98,278 |
| All project proofs and dependencies | 1,306,626,167 | 106,372 |

Both passed. Rebuilding the project with the same pinned dependency cache reproduced the reader file byte for byte. Its whole-library file was 192 bytes smaller. [One generated equation](../NewResults/Annulus/Quadrant.lean#L55) used a different bound-variable name. The types and proofs agree up to that renaming. All three checkers accepted both versions of the library export. See the [external report](Nanoda.txt) for the statements printed by Nanoda and the [audit record](Stage19.txt) for the file digests. The counts differ from the Lean dependency walk. The export includes the additional reader’s statement and the export format groups inductives with their constructors and recursors. The three axioms in both exports are `propext`, `Classical.choice` and `Quot.sound`.

To compare two accepted files, run `python3 -B TFIMCKG/Unconditional/compare.py first.ndjson second.ndjson`. The [comparison script](compare.py) resolves the name tables. It compares the records in order and allows a different display name on a binder, since bound variables refer to their binders by index. A different order of declarations may need further inspection. The script also reads gzip files ending in `.gz`. Run the proof checkers on both files separately.

### Reproduction without precompiled mathlib

A separate checkout started with no Lean object files in the project or in any of the nine pinned dependencies. It rebuilt 4,064 dependency modules, including 3,780 from mathlib, then checked all project sources. Lean replayed each of the 2,454 modules and then the aggregate from an empty environment. The logs for both the standard and extended checks matched the corresponding logs from the cached build byte for byte. The [record](Stage19.txt) gives the build settings, checks of the package revisions and hashes of the resulting exports.

During that build, three generated name components in mathlib’s proof of the Faà di Bruno formula changed. They label six binders in the reader certificate. The whole-library export had the same six renamings and five more in the generated equations for `TFIMCKG.elbowBond`, compared with the original export. The kernels checked the regenerated files independently. When comparing exports, keep the raw digest to identify the particular file. To check the same structure across builds, run

```sh
python3 -B TFIMCKG/Unconditional/compare.py --digest square-proof/Square.ndjson
python3 -B TFIMCKG/Unconditional/compare.py --digest library-proof/Square.ndjson
```

| Certificate | SHA-256 after resolving names and omitting binder labels |
| --- | --- |
| Reader | `504bb7618868afbe1f09567e9ff33704cc84b9eff937191d385d45dab8f315dd` |
| Whole library | `4016368d0d56175abee9bc163c6714cd7684e98c39b787b53fd05249a22403e0` |

The digest keeps record order, expression indices, declaration names, types and proof terms. A different record order can change the digest. Use the proof checkers to decide whether a file is valid.

### Check a portable export

To check a saved export without a Lake project or mathlib, use the tools in the Lean 4.35.0 distribution. For example, from a copy of `square-proof` run

```sh
leanchecker --from-export Square.ndjson
nanoda_bin check.json
```

The configuration sets `pp_options.proofs` to false to keep the printed report readable. Both checkers receive the proof terms. The configuration rejects every unlisted axiom.

Both files also passed `lean4lean --import Square.ndjson`. Use the portable import with this tool. Its direct reader rejected the compiled file header on the test machine. The [audit record](Stage19.txt) reconciles the different declaration counts.

### Check the reader’s examples

[Nine additional tests](ReaderTests.lean.txt) exercise the literal time bound at one site, the zero-field critical lower bound at $L=8$, both ordered inequalities at $K=K_{\ast}+1$, and the critical upper bound at all positive sizes. They also check the Pauli normalization, matrix exponential and trace-norm formulas.

```sh
probe=$(mktemp -d)
cp TFIMCKG/Unconditional/Manuscript.lean.txt "$probe/Manuscript.lean"
cp TFIMCKG/Unconditional/ReaderTests.lean.txt "$probe/ReaderTests.lean"
lake env lean -R "$probe" -o "$probe/Manuscript.olean" "$probe/Manuscript.lean"
LEAN_PATH="$probe" lake env lean "$probe/ReaderTests.lean"
```

## Stage 12 · The five mixing bounds

The [definition](Mixing/Time.lean) tests every positive semidefinite trace-one state. The equivalence `mixingTime_eq_inf_sup` proves the literal infimum and supremum formulation used in the paper. The time set is nonempty at every positive error in the physical regime. The same constants work for both boundary conditions and are independent of $L$ and the error.

| Regime | Range | Conclusion |
| --- | --- | --- |
| [Disordered](Mixing/Disordered.lean) | $g>0$, $0\le K<K_*(g)$, $L\ge1$ | $t_{\rm mix}(\varepsilon)\le C(\log L+\log(1/\varepsilon))$ |
| [Critical lower](Mixing/Critical.lean) | $g\ge0$, $K=K_*(g)$, $L\ge8$ | $t_{\rm mix}(1/4)\ge cL^2/(\log L)^2$ |
| [Critical upper](Mixing/Critical.lean) | $g>0$, $K=K_*(g)$, $L\ge1$ | $t_{\rm mix}(\varepsilon)\le C(L+2)^C(1+\log(1/\varepsilon))$ |
| [Ordered lower](Mixing/Ordered.lean) | $g>0$, $K>K_*(g)$, sufficiently large $L$ | $t_{\rm mix}(1/4)\ge \exp(cL)$ |
| [Exponential upper](Mixing/Ordered.lean) | $g>0$, $K\ge0$, $L\ge3$ | $t_{\rm mix}(1/4)\le \exp(CL)$ |

Both accuracy-dependent assertions hold for $0<\varepsilon<1$. For $L=1$ the [initial distance](Mixing/Initial.lean) is bounded by a constant strictly less than one, so the rapid bound also holds as the tolerance approaches one. With the project's unordered distinct-site bonds, the $L=1,2$ periodic Hamiltonians agree with the corresponding free Hamiltonians. The proof uses this for the critical upper bound.

```sh
lake build +TFIMCKG.Unconditional.Mixing.Main:olean
probe=$(mktemp -d)/Mixing.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Mixing.Main
#check TFIMCKG.tfim_mixing_2d
#check TFIMCKG.Mixing.mixingTime_eq_inf_sup
#print axioms TFIMCKG.tfim_mixing_2d
LEAN
lake env lean "$probe"
lake env leanchecker --verbose TFIMCKG.Unconditional.Mixing
```

[Stage 12 evidence](Stage12.txt) includes the compiled statements, source and theorem fingerprints, independent reviews, replay and the transitive scan of all 96 modules added so far. The current article's Theorem 1.1 corresponds to Theorem 1.3 of the repository's December 14 PDF. The first item here is restricted to the square. Higher-dimensional disordered mixing and the general path theorem are outside this verification.

## Stage 13 · Definitions and detailed rates

* [Trace](Correspondence/Trace.lean) proves $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ for every finite square complex matrix, including singular matrices.
* [Definitions](Correspondence/Definitions.lean) gives the infimum over nonnegative times with the supremum of the half trace distance. It also expresses $K_*(g)$ using the central magnetization of free boxes. The side length tends to infinity before the positive longitudinal field tends to zero.
* [RodL2](Correspondence/RodL2.lean) identifies the bounded-test gap with the infimum over all real square-integrable observables of positive variance. The numerator sums conditional variances for the resampling of each entire trajectory at rate one.
* [Rates](Correspondence/Rates.lean) gives the critical trajectory-gap and comparison bounds, the critical and ordered Gaussian gap upper bounds, the detailed polynomial and exponential gap, entropy and time bounds, and disordered entropy decay including singular states.

The [Stage 13 report](Stage13.txt) records the exact types, reviewed fingerprints and transitive audit. The estimates use the original extensive time normalization throughout.

## Stage 14 · Right-continuous trajectories

The manuscript counts a jump at its time. The older strict-prefix readout counts the same jump just afterward. [RightRods](Correspondence/RightRods.lean) proves the right-continuous paths close at the endpoints almost surely. It proves equality of integrated actions sample by sample and equality of the two laws by comparing measurable cylinders. The paths can differ at a jump time. This distinction matters on an uncountable time interval.

[Stage 14 evidence](Stage14.txt) includes the right-read L² gap and independent checks. [All.lean](All.lean) imports the theorem and the correspondence results. [CheckStatements.lean.txt](CheckStatements.lean.txt) provides independent Lean examples for the manuscript formulas, including the real quotient space and the complex extension.

## Stage 15 · The product reference and the partition function

[Reference](Correspondence/Reference.lean) identifies the joint reference on every finite array as a product of independent one-site laws. Each trajectory starts at a fair sign and flips at rate $g$, conditional on an even number of flips. The proof covers the full interval and includes $g=0$.

[Normalization](Correspondence/Normalization.lean) proves the exact identity
$$Z_{\rm traj}=\frac{\operatorname{Tr}(e^{-Q})}{(2\cosh g)^{L^2}}$$
for $L\ge 1$, $g>0$ and both boundaries. It uses the same unnormalized trace as the Gibbs state. See the [Stage 15 checks](Stage15.txt) for the types and proof fingerprints.

## Stage 16 · The trajectory update

The conditional law in the manuscript is recovered for every bounded measurable observable, so the check includes every measurable event. [Refreshing one component](Correspondence/Refresh.lean) preserves the independent reference. [Resampling](Correspondence/Resampling.lean) computes the conditional expectation given every other trajectory. [The local action](Correspondence/LocalAction.lean) removes the exterior factor. [The update](Correspondence/LocalUpdate.lean) has a positive normalizer and sums the rate-one contributions over sites.

[Trajectory](Correspondence/Trajectory.lean) proves that the resulting Rayleigh infimum equals the gap used in the quantum comparison. [CheckTrajectory.lean.txt](CheckTrajectory.lean.txt) checks this against the full L² infimum, verifies the one-site bridge and partition function, and tests the signs and corner degrees. [Stage 16 evidence](Stage16.txt) records the independent reviews, kernel replay and scan.

## Stage 17 · Exact generator, spectral gap and entropy rate

* [Sampler](Correspondence/Sampler.lean) gives the sum of the Pauli interactions on unordered bonds and the Gaussian state generator at $\beta=1$. It proves integrability and evaluates the coherent filter on energy matrix units including equal energies.
* [Clock](Correspondence/Clock.lean) proves that dividing the proposals by $\sqrt{3L^2}$ multiplies the worst-case mixing time by $3L^2$. The coherent term scales with the dissipator.
* [GapForm](Correspondence/GapForm.lean) proves positivity and attainment of the spectral gap and identifies the two quotients in Definition 2.4.
* [Dissipation](Correspondence/Dissipation.lean) gives the real trace formula, the derivative at zero and the equivalence of faithful-input MLSI with contraction on all states. [Optimal](Correspondence/Optimal.lean) proves the maximum characterization and the phase estimates with that same rate. In the ordered phase the gap, optimal ordinary MLSI rate and inverse mixing time are simultaneously $e^{-\Theta(L)}$.

[CheckSampler.lean.txt](CheckSampler.lean.txt) tests the physical formulas and constants. [Stage 17 evidence](Stage17.txt) includes proof references starting at the five-bound theorem, which reaches 20,027 project declarations in 2,188 modules. The complete dependency set has 97,275 declarations and uses only `propext`, `Classical.choice` and `Quot.sound`.

## Stage 18 · The six conversions in the square model

[Square](Correspondence/Square.lean) maps each item of the current Proposition 2.7 to a theorem for this sampler. [Pure](Correspondence/Pure.lean) exhibits a unit vector whose rank-one projector witnesses the lower bound for every nonnegative time. [Hitting](Correspondence/Hitting.lean) proves that the maximum over states is attained and the qualifying times form the closed ray starting at the infimum.

[Floor](Correspondence/Floor.lean) identifies the smallest Gibbs eigenvalue $m$ with the best scalar matrix lower bound. [Conversions](Correspondence/Conversions.lean) and [EntropyTime](Correspondence/EntropyTime.lean) give the two trace-distance clocks and the two-sided rate estimate
$$\frac{\lambda}{2(2+\log(1/m))}\leq\alpha\leq 2\lambda.$$
The coefficient agrees with the supplied TeX. The December 14 draft's extra factor of $\pi$ is outside the claim. [Conversion tests](CheckConversions.lean.txt) include the operator norm, singular inputs and endpoint tolerances. [Stage 18 evidence](Stage18.txt) records the review, replay and source fingerprints.

## Proof inputs

| Input | Status |
| --- | --- |
| EX2 · Ding–Song–Sun single-site comparison | Discharged by [finiteIsingDSS](DSS/SingleSite.lean). Apply directly to the existing DSS arguments. |
| O4 · finite Griffiths–Hurst–Sherman | Discharged by [finiteIsingGHS](GHS/Finite.lean). Supplies the ordered-phase GHS argument. |
| EX1 · subcritical sharpness | Discharged by [subcriticalSharpness](Sharpness/Free.lean). Both inputs of the polynomial critical proof are now available. |
| Product Gross | Discharged by [qubitProductGross](Gross/Main.lean) with a uniform constant $4\log 3$. |
| CDL single-pair derivative bound | Discharged by [entropyFlowCDLSinglePairBound_exists](CDL/SinglePair.lean). |
| O1 · plus-boundary magnetization limit | Discharged by [orderedBGFinitePlusGhostMean_tendsto](Plus/Limit.lean). |
| O2–O3 · continuum random-cluster measures | Discharged by [countable agreement](Agreement/Limits.lean), the [moving pair limit](Unique/UpperPair.lean) and [simultaneous uniqueness](Upper/Uniqueness.lean). See [ordered slowdown](Ordered/Slowdown.lean). |
| Final assembly | Proved in [Mixing/Main.lean](Mixing/Main.lean). See the [compiled type and evidence](Stage12.txt). |

## Stage 11 · Unconditional critical polynomial rates

[The original K4 declaration](../../Drafts/K4.lean) now has a checked proof of Theorem 2.11. The sole change in the frozen file is the one-line application of the [production provider](../NewResults/Providers/K4.lean). Both declarations have the original registered type. The provider applies the conditional theorem to the proofs of subcritical sharpness and the finite single-site comparison. The only inputs to the theorem are a real transverse field and its strict positivity.

[The verification record](Stage11.txt) includes independent proof and seal review, source and type fingerprints, both kernel replays, all 18 manifest-driven axiom reports and the transitive scan of 2,420 project modules at this stage. The five earlier conditional declarations preserve their published signatures.

```sh
lake build +TFIMCKG.NewResults.Providers.K4:olean
python3 -B scripts/audit_verified.py
lake env leanchecker --verbose TFIMCKG.NewResults.Providers.K4 Drafts.K4
```

## Stage 10 · Subcritical sharpness

[subcriticalSharpness](Sharpness/Free.lean) proves the existing `DisorderedBGPoissonFreeSharpness` proposition with no external premise. For $g>0$ and $0\le K<K_*(g)$ the free susceptibility on centered squares converges to the finite value $g\chi(K,g)$. The physical time integral is over $[0,g]$. The independent check also verified interval integrability at every finite site.

1. [Differentiating the finite law](Sharpness/Score.lean) turns a change of coupling into a sum of covariances. A [closed cut](Sharpness/GhostCut.lean) and the [exploration budget](Sharpness/Budget.lean) bound the temporal contributions uniformly over all meshes. The direct field contribution has coefficient one before the error term.
2. For an upper bound $P$ on the spatial coupling, put $F=2+8g\exp(2(4P+1))$. When all one-point means are at most $B$, [the path derivative](Sharpness/Rates.lean) and [the mean value theorem](Sharpness/Halving.lean) bound the mean at $(k-FPB,h/2)$ by half the starting mean plus $(F+1)B^2$, whenever $k-FPB>0$ and $0<h\le1$.
3. [Transfer](Transfer/Step.lean) takes the mesh limit at fixed volume, then the volume limit. [Iteration](Iteration/Slope.lean) starts strictly between the target and the thermal threshold and gives a bounded slope along fields decreasing to zero, also for target $K=0$.
4. [Finite-volume response](Slope/Finite.lean) bounds the integrated zero-field correlation in every box by the same slope. Volume monotonicity and the time change $t\mapsto t/g$ give the requested limit.

[Stage 10 record](Stage10.txt) contains source hashes, the exact proposition, checks of the axioms, kernel replay and the closure scan for the 20 modules in the sharpness proof. Eleven files are new at this stage. Independent review covered the field coefficient, differentiability, all limits, the physical normalization, and the zero-coupling endpoint. This proves the specific susceptibility assertion needed here, without using a separate continuum sharpness theorem.

```sh
lake build +TFIMCKG.Unconditional.Sharpness.Free:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Sharpness TFIMCKG.Unconditional.Transfer TFIMCKG.Unconditional.Iteration TFIMCKG.Unconditional.Slope
probe=$(mktemp -d)/Sharpness.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Sharpness.Free
#print TFIMCKG.DisorderedBGPoissonFreeSharpness
#print axioms TFIMCKG.subcriticalSharpness
LEAN
lake env lean "$probe"
```

## Stage 9 · Ordered phase

[tfim_ordered_slowdown](Ordered/Slowdown.lean) proves exponentially small spectral gaps for both boundary conditions under just $g>0$ and $K>K_*(g)$. The result holds even when the target $K$ belongs to the exceptional set in Stage 8. The proof chooses a nonexceptional intermediate coupling strictly above the thermal threshold. [Physical registration](Ordered/Physical.lean) uses $K=g\rho/2$ and $h=g\gamma$ with volume taken to infinity before the field goes to zero. A final step will translate this gap bound into a mixing-time lower bound.

For a common free and wired cylinder limit at positive coupling, [finite edge tests](Unique/Response.lean) recover a spin pair along a path up to [a controlled defect](Unique/Defect.lean). The estimator is bounded at each fixed dyadic resolution. [The two limits](Unique/UpperPair.lean) use cylinder convergence first, then finer resolution, so the raw bound need not be uniform in resolution. The resulting moving wired pair converges to the intrinsic free pair. [Two-arm events](Upper/Gap.lean) and a [common full-measure set](Upper/Uniqueness.lean) give uniqueness simultaneously for every pair of space-time points.

The independent review checked the shell quotient, coincident points, bin boundaries, order of limits, countable representatives, and the common-law hypothesis. It also checked the physical hypotheses and both boundaries against the slowdown direction of Theorem 2.10(ii), pp. 15 and 167–168 for the uniqueness input in Lemma M.7. [Stage 9 record](Stage9.txt) includes kernel replay of the 17 new modules, declarations, hashes and a transitive scan of 49 project modules.

```sh
lake build +TFIMCKG.Unconditional.Ordered.Slowdown:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Unique TFIMCKG.Unconditional.Upper TFIMCKG.Unconditional.Ordered
probe=$(mktemp -d)/Ordered.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Ordered.Slowdown
#check TFIMCKG.tfim_ordered_slowdown
#print axioms TFIMCKG.tfim_ordered_slowdown
LEAN
lake env lean "$probe"
```

## Stage 8 · Free and wired agreement

At every fixed $g>0$, [orderedBGNativeDyadicLimits_countable](Agreement/Limits.lean) proves equality of any two genuine free and wired dyadic limits outside a countable set of couplings. The exceptional set can depend on $g$ and includes zero. The companion theorem [orderedBGNativeDyadicCountableAgreement](Agreement/Limits.lean#L54) constructs the two families with the required ratio $\rho=2K/g$ and the two convergence statements for every $K\ge 0$.

The [pressure comparison](Agreement/MeshPressure.lean) bounds the price of wiring by a boundary term. The [density argument](Agreement/DensityLimit.lean) orders the wired density at one coupling below the free density at any larger coupling. Thus the open intervals where a gap occurs at each coupling are disjoint, giving countability. [Translated interior bonds](Agreement/LocalBridge.lean) turn the density bound into a local bound. [The time-column estimate](Agreement/LocalRod.lean) also controls deaths. The [finite-cylinder argument](Agreement/Cylinder.lean) then gives equality of the full dyadic laws. This step makes no assumption of uniqueness of the unbounded cluster.

Independent review checked the limiting order, area normalization, both types of marks, repeated labels, and physical units. [Stage 8 record](Stage8.txt) includes replay of the thirteen new files and the closure scan with ten earlier modules.

```sh
lake build +TFIMCKG.Unconditional.Agreement.Limits:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Agreement
probe=$(mktemp -d)/Agreement.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Agreement.Limits
#print axioms TFIMCKG.orderedBGNativeDyadicLimits_countable
#print axioms TFIMCKG.orderedBGNativeDyadicCountableAgreement
LEAN
lake env lean "$probe"
```

## Stage 7 · Single-pair entropy derivative

[entropyFlowCDLSinglePairBound_exists](CDL/SinglePair.lean) supplies one nonnegative constant, independent of dimension, for [the single-pair interface](../EntropyFlowCDLContract.lean#L16) used in the proof of [the entropy estimate](https://arxiv.org/abs/2612.38475v1). The reference is the positive Gibbs square root. The normalized Hermitian trial matrix may have signed or zero eigenvalues.

The argument follows [Chen, Ding and Lu, Appendix C](https://arxiv.org/abs/2610.31571). First [factor the spectral kernel](CDL/Kernel.lean), treating coincident arguments and zero trial eigenvalues explicitly. Cauchy estimates and one-variable Fourier inversion give an integrable bound for the two frequency factors. [Cauchy–Schwarz](CDL/Contraction.lean) is applied before integration, so the number of coordinates contributes no constant. Finally [the matrix differential](CDL/Differential.lean) and [the two endpoint integrals](CDL/Endpoint.lean) match the original interface.

The [checks](Stage7.txt) cover all fourteen modules. Independent review checked the frequency and adjoint signs, normalization, dimension independence and treatment of singular inputs. The following test exhibits the derivative as well as its bound. No particular numerical constant or stronger integral identity is required.

```sh
lake build +TFIMCKG.Unconditional.CDL.SinglePair:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.CDL
probe=$(mktemp -d)/SinglePair.lean
cat > "$probe" <<'LEAN'
module
public import TFIMCKG.Unconditional.CDL.SinglePair

open TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
#check TFIMCKG.entropyFlowCDLSinglePairBound_exists
#print axioms TFIMCKG.entropyFlowCDLSinglePairBound_exists
#print axioms TFIMCKG.CDL.kernel_factorization
#print axioms TFIMCKG.CDL.contraction
#print axioms TFIMCKG.CDL.logD_mul
#print axioms TFIMCKG.CDL.RootMode.refD_eq
#print axioms TFIMCKG.CDL.pairTerm_re
#print axioms TFIMCKG.CDL.pairTerm_full
#print axioms TFIMCKG.CDL.signal_eq
#print axioms TFIMCKG.entropyFlowEntropyAmbient_hasFDerivAt

example : ∃ c : ℝ, 0 ≤ c ∧ EntropyFlowCDLSinglePairBound c :=
  entropyFlowCDLSinglePairBound_exists

example : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (Y H C : Matrix n n ℂ),
    Y.IsHermitian → ‖gaussianVectorizeEquiv n Y‖=1 → H.IsHermitian → Cᴴ=-C →
    let Ω := gibbsSqrt Q hQ
    ∃ D : (Matrix n n ℂ×Matrix n n ℂ)→L[ℝ]ℝ,
      HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω) ∧
      |D (H*Y*C-C*Y*H,H*Ω*C-C*Ω*H)|≤
        c*entropyEndpointIntegral hQ H Y*entropyEndpointIntegral hQ C Y := by
  obtain ⟨c,hc,h⟩ := entropyFlowCDLSinglePairBound_exists
  refine ⟨c,hc,?_⟩
  intro n _ _ _ Q hQ Y H C hY h₁ hH hC Ω
  obtain ⟨D,hD⟩ := entropyFlowEntropyAmbient_hasFDerivAt Y Ω (gibbsSqrt_posDef Q hQ)
  exact ⟨D,hD,h n Q hQ Y H C hY h₁ hH hC D hD⟩
LEAN
lake env lean "$probe"
```

## Stage 6 · Influence through a closed cut

If a bit $i$ lies inside a region and a nonnegative increasing test $f$ depends only on the exterior when the cut $H$ is closed, then

$$
\operatorname{Cov}(f,X_i)\leq
  \frac{\Pr(X_i=0)}{\Pr(X_H=0)} \sum_{j\in H}\operatorname{Cov}(f,X_j).
$$

[Cost](Sharpness/Cost.lean) proves the conditional version using FKG. [Isolation](Sharpness/Isolation.lean) exchanges the exterior bonds and colors of two replicas to obtain exact independence under the closed cut. [Cut](Sharpness/Cut.lean) supplies finite-energy constants for free FK weights and verifies locality of two tests. [Pin](Sharpness/Pin.lean) applies this to the all-plus probability on exterior pins. Summing over a full time column cancels the factor $1/(M+1)$ in the cost of a time bond. The resulting excess is at most the incident spatial excess times $2g\exp(2\sum_{e\sim x}J_e)$ for a column $x$ outside the pin set.

The [run record](Stage6.txt) covers four new modules with a closure scan including their five dependencies from Stage 5. A separate reviewer checked the conditional inequality, both weight identities, and the time-column normalization.

```sh
lake build +TFIMCKG.Unconditional.Sharpness.Pin:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Sharpness
probe=$(mktemp -d)/Pin.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Sharpness.Pin
#print axioms TFIMCKG.Sharpness.cut_cov_le
#print axioms TFIMCKG.Sharpness.pin_temporal_sum_le
LEAN
lake env lean "$probe"
```

## Stage 5 · Decision trees for finite random-cluster laws

For a finite, strictly positive, log-supermodular law and a monotone indicator $f$, [Law.osss](Sharpness/OSSS.lean) bounds $p(1-p)$, where $p=E[f]$, by $\sum_i E[r_i] \operatorname{Cov}(f,X_i)$. In every undecided cylinder there must be some unexamined bit $i$ with $r_i=1$ throughout that cylinder. All $r_i$ are nonnegative. The formal argument uses a recursive coupling of two transcripts, exact conditional probabilities, and the FKG inequality. It is inspired by [Duminil-Copin, Raoufi and Tassion, Theorem 1.1](https://www.ihes.fr/~raoufi/papers/FK-OSSS.pdf).

[cluster_osss](Sharpness/Cluster.lean) applies the bound to free FK weights with strictly positive edge strengths. The algorithm starts at a designated vertex, which can be the field ghost. At an undecided step some unexamined edge meets the component in the lower completion, so it will meet the component in every compatible configuration. The cost thus only charges the probability of touching this component. The [checks](Stage5.txt) and independent review cover this finite result. The mesh estimates and the passage to bounded infinite-volume susceptibility are separate steps.

```sh
lake build +TFIMCKG.Unconditional.Sharpness.Cluster:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Sharpness
probe=$(mktemp -d)/Cluster.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Sharpness.Cluster
#print axioms TFIMCKG.Sharpness.Law.osss
#print axioms TFIMCKG.Sharpness.cluster_osss
LEAN
lake env lean "$probe"
```

The starting release at 435256d also passed a fresh audit. We rebuilt the 2,321 original library modules, checked all 17 recorded endpoints and replayed the eight sealed drafts. The transitive scan of 2,329 original modules matched [the release record](../../docs/verification/ReleaseClosure.txt). K4 remains quarantined. None of these checks promotes a conditional result to an unconditional one.

## Stage 4 · Matching the plus-wall and thermal definitions

[orderedBGFinitePlusGhostMean_tendsto](Plus/Limit.lean) proves convergence of the actual [plus-wall ghost mean](../OrderedBGWiredPlusRegistration.lean) to the one-sided thermal magnetization for all $K\ge 0$ and $g>0$. At fixed positive field $v$, the finite spin pressure bounds the excess mean on a square of side $2r+1$ by $4K/(v(2r+1))$. The [comparison of translated boxes](Plus/Square.lean) counts both wall incidences at corners. Taking the volume limit before lowering the field makes the perimeter error vanish. For the reverse inequality the plus wall dominates larger free boxes and one sends the field to zero at fixed inner volume.

Independent review checked the direction of the bounds, geometry and order of limits. [Run record](Stage4.txt).

```sh
lake build +TFIMCKG.Unconditional.Plus.Limit:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Plus
probe=$(mktemp -d)/Plus.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Plus.Limit
#check TFIMCKG.orderedBGFinitePlusGhostMean_tendsto
#print axioms TFIMCKG.orderedBGFinitePlusGhostMean_tendsto
LEAN
lake env lean "$probe"
```

## Stage 3 · Infinite-volume cylinder limits

[orderedBGNativeDyadicLimits_exist](Limit/Wired.lean) gives both convergence fields from [OrderedBGNativeDyadicComparison](../OrderedNativeFromBGMovingWired.lean#L124) at every $v\geq 0$ and $g>0$. The [free limit](../OrderedFKAmbientFreeDyadicLimit.lean#L61) was already established. For the wired law a finite set of physical dyadic tests eventually lies entirely in the retained coordinates. The wired probability of a positive cylinder then decreases as the surrounding halo grows. The resulting limits determine a probability measure and convergence for all finite tests.

A separate review checked the two quantifiers and boundary conventions. The equality of these laws and uniqueness of the unbounded cluster still need proofs. See [run evidence](Stage3.txt). To reproduce this stage run

```sh
lake build +TFIMCKG.Unconditional.Limit.Wired:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Limit
probe=$(mktemp -d)/Wired.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Limit.Wired
#check TFIMCKG.orderedBGNativeDyadicLimits_exist
#print axioms TFIMCKG.orderedBGNativeDyadicLimits_exist
LEAN
lake env lean "$probe"
```

## Stage 2 · Product reference state

[qubitProductGross](Gross/Main.lean) supplies exactly [EntropyFlowProductGrossBound](../EntropyFlowProductAnchorIntegration.lean#L52) for all sizes and both boundary conditions. It concerns the maximally mixed qubit reference at zero Hamiltonian. The general nontracial [Lemma D.2, equation D.14](https://arxiv.org/abs/2612.38475v1) has broader scope.

The proof first bounds a weighted convolution on two-bit labels. For the normalized Weyl basis, this gives a fourth-moment bound of $1/d$ after damping each excited site by $1/3$. Applying three-lines to a finite exponential sum in an eigenbasis and differentiating at zero gives the entropy estimate. A zero eigenvalue contributes an identically zero term. The argument treats signed and singular Hermitian inputs, and uses the original excitation count without a volume factor.

An independent review checked all eleven modules, the normalization, the phase convention, singular inputs, and the identification with the existing statement. The [run record](Stage2.txt) contains SHA-256 hashes, kernel replay and the transitive axiom scan. To reproduce this stage run

```sh
lake build +TFIMCKG.Unconditional.Gross.Main:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.Gross
probe=$(mktemp -d)/Product.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Gross.Main
open TFIMCKG
example : ∃ C : ℝ, 0 ≤ C ∧ EntropyFlowProductGrossBound C := qubitProductGross
#print axioms qubitProductGross
LEAN
lake env lean "$probe"
```

## Stage 1 · Finite Ising inputs

* [Ding–Song–Sun, Theorem 1.1](https://arxiv.org/pdf/2107.09243#page=2) is used with the perturbation $t\delta_y$. The proof inducts on the vertex count and the support of the perturbation, using exact finite pinning and a two-component mixture. The conclusion covers arbitrary signed finite background fields, including $x=y$. The new provider matches [the existing predicate](../DisorderedDSSSimpleGraph.lean#L69).
* The [GHS predicate](../OrderedFiniteGHSInterpolation.lean#L23) is exactly the third spin cumulant bound in the [December source, p. 168, line 6086](https://arxiv.org/abs/2612.38475v1) and v1 line 8112. The proof takes four independent replicas. A signed Hadamard transform turns the cumulant into $-1/4$ of a moment with nonnegative expansion. It allows repeated observation sites, loops, parallel edges, and zero couplings.

See the [GHS](GHS/Finite.lean) and [DSS](DSS/SingleSite.lean) source files. Both provider statements are closed. Each was checked against its original definition by a separate reviewer. The GHS contributor reviewed DSS and the DSS contributor reviewed GHS. The integration review checked the unchanged predicates and source hashes. These are new proofs in separate modules. No frozen statement was changed. At this stage the K4 draft was still outside the imports. Stage 11 sealed it. No new draft, unregistered placeholder, custom axiom, seal, erratum or pending ruling was introduced.

## Reproduce stage 1

From the repository root with its pinned toolchain, use

```sh
lake exe cache get
lake build +TFIMCKG.Unconditional.DSS.SingleSite:olean +TFIMCKG.Unconditional.GHS.Finite:olean
lake env leanchecker --verbose TFIMCKG.Unconditional.DSS TFIMCKG.Unconditional.GHS
probe=$(mktemp -d)/FiniteInputs.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.DSS.SingleSite
import TFIMCKG.Unconditional.GHS.Finite
open TFIMCKG
example : DisorderedStandardFiniteDSSSingleSite := finiteIsingDSS
example : DisorderedFiniteDSS := disorderedFiniteDSS_of_standard_single_site finiteIsingDSS
example : OrderedFiniteFerromagneticIsingGHS := finiteIsingGHS
#print axioms finiteIsingDSS
#print axioms finiteIsingGHS
LEAN
lake env lean "$probe"
```

See [the local run record](Stage1.txt) for source hashes, declaration counts and replay results. These checks cover the nine new modules. The original [release report](../../docs/verification/SCOPE.md) describes the earlier conditional endpoints.
