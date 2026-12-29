# How the five mixing bounds are proved

[Theorem and ranges](../README.md#the-five-bounds) · [Checked proof record](../TFIMCKG/Unconditional/Stage20.txt) · [Statement written with mathlib alone](../TFIMCKG/Unconditional/MathlibStatement.lean.txt#L27-L108)

**The critical upper bound uses two results that were assumptions in the earlier release.** The new proof supplies [subcritical sharpness](../TFIMCKG/Unconditional/Sharpness/Free.lean#L33) and [the finite Ding–Song–Sun inequality](../TFIMCKG/Unconditional/DSS/SingleSite.lean#L15). Both also enter the disordered argument. The ordered lower bound uses its own correlation and limit results.

## Start at the formal statement

[`Reader.paper`](../TFIMCKG/Unconditional/MathlibStatement.lean.txt#L27) spells out the model and bounds. The proof has no parameters. Following references in proof terms leads from [`Reader.explicitSquare`](../TFIMCKG/Unconditional/Explicit.lean.txt#L21) to [`Reader.square`](../TFIMCKG/Unconditional/Manuscript.lean.txt#L20) to [`tfim_mixing_2d`](../TFIMCKG/Unconditional/Mixing/Main.lean#L21). That last proof references the five entries below directly. Each proof link points to the corresponding source line. All declaration names in this guide omit the common `TFIMCKG.` prefix.

| Claim | Lean proof | Reachable declarations |
| --- | --- | ---: |
| Disordered upper bound | [`Mixing.rapidMixing`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L45) | 78,793 |
| Critical lower bound | [`Mixing.criticalSlowdown`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L139) | 67,166 |
| Critical upper bound | [`Mixing.criticalMixing`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L147) | 81,433 |
| Ordered lower bound | [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) | 75,283 |
| Exponential upper bound | [`Mixing.exponentialUpper`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L57) | 69,189 |

Counts include the proof, its statement and their transitive dependencies, including Lean and mathlib. The sets overlap. The only axioms reachable from each of the five proofs are `propext`, `Classical.choice` and `Quot.sound`. The physical restrictions remain part of each theorem.

## Follow the proof terms

Each arrow below is a direct reference in the preceding declaration’s value. The paths document which named inputs the proofs actually use. They do not show that every possible proof needs those inputs.

### Why logarithmic mixing follows below the threshold

A uniform modified log-Sobolev inequality controls entropy decay. Its proof applies the finite susceptibility result below the threshold, the single-site Ding–Song–Sun inequality, a product Gross inequality for qubits and the single-pair entropy derivative estimate. The argument treats the one-site square separately when the allowed error is close to one.

- [`Mixing.rapidMixing`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L45) → [`Mixing.disorderedMLSI`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L17) → [`subcriticalSharpness`](../TFIMCKG/Unconditional/Sharpness/Free.lean#L33)
- [`Mixing.rapidMixing`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L45) → [`Mixing.disorderedMLSI`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L17) → [`finiteIsingDSS`](../TFIMCKG/Unconditional/DSS/SingleSite.lean#L15)
- [`Mixing.rapidMixing`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L45) → [`Mixing.disorderedMLSI`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L17) → [`qubitProductGross`](../TFIMCKG/Unconditional/Gross/Main.lean#L12)
- [`Mixing.rapidMixing`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L45) → [`Mixing.disorderedMLSI`](../TFIMCKG/Unconditional/Mixing/Disordered.lean#L17) → [`entropyFlowCDLSinglePairBound_exists`](../TFIMCKG/Unconditional/CDL/SinglePair.lean#L17)

### Why critical slowing includes zero transverse field

The existing critical obstruction gives a lower bound on every qualifying time. The proof converts the logarithm with argument $L+2$ to a logarithm of $L$ for $L\ge 8$ and then passes to the first qualifying time. The field restriction here is $g\ge 0$.

- [`Mixing.criticalSlowdown`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L139) → [`Mixing.criticalLower`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L14) → [`tfim_critical_three_rates_logTwo_at_fixed_field`](../TFIMCKG/CriticalTFIMDarkRates.lean#L11)

### Where the two critical inputs are supplied

The critical rate proof applies the earlier conditional proof to the subcritical sharpness and Ding–Song–Sun theorems. Both are proved in the project. The mixing-time argument handles the small periodic squares and the full tolerance interval $0<\varepsilon<1$. It requires $g>0$.

- [`Mixing.criticalMixing`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L147) → [`tfim_critical_polynomial_rates_proof`](../TFIMCKG/NewResults/Providers/K4.lean#L16) → [`subcriticalSharpness`](../TFIMCKG/Unconditional/Sharpness/Free.lean#L33)
- [`Mixing.criticalMixing`](../TFIMCKG/Unconditional/Mixing/Critical.lean#L147) → [`tfim_critical_polynomial_rates_proof`](../TFIMCKG/NewResults/Providers/K4.lean#L16) → [`finiteIsingDSS`](../TFIMCKG/Unconditional/DSS/SingleSite.lean#L15)

### Where the infinite-volume inputs enter

The ordered argument uses the plus-boundary limit, agreement of the free and wired limits outside a countable exceptional set, the finite GHS inequality, pair convergence and uniqueness of the unbounded cluster. The final step chooses one exponent and a common size cutoff for both boundaries.

- [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) → [`tfim_ordered_slowdown`](../TFIMCKG/Unconditional/Ordered/Slowdown.lean#L21) → [`Ordered.registrations`](../TFIMCKG/Unconditional/Ordered/Physical.lean#L57) → [`orderedBGFinitePlusGhostMean_tendsto`](../TFIMCKG/Unconditional/Plus/Limit.lean#L56)
- [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) → [`tfim_ordered_slowdown`](../TFIMCKG/Unconditional/Ordered/Slowdown.lean#L21) → [`orderedBGNativeDyadicCountableAgreement`](../TFIMCKG/Unconditional/Agreement/Limits.lean#L54)
- [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) → [`tfim_ordered_slowdown`](../TFIMCKG/Unconditional/Ordered/Slowdown.lean#L21) → [`finiteIsingGHS`](../TFIMCKG/Unconditional/GHS/Finite.lean#L94)
- [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) → [`tfim_ordered_slowdown`](../TFIMCKG/Unconditional/Ordered/Slowdown.lean#L21) → [`Unique.upperPair_tendsto`](../TFIMCKG/Unconditional/Unique/UpperPair.lean#L57)
- [`Mixing.orderedSlowdown`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L72) → [`tfim_ordered_slowdown`](../TFIMCKG/Unconditional/Ordered/Slowdown.lean#L21) → [`Upper.uniqueness_of_inputs`](../TFIMCKG/Unconditional/Upper/Uniqueness.lean#L49)

### Why the upper estimate holds at every coupling

The rate estimate applies at every $K\ge0$ and $g>0$. At tolerance $1/4$ the proof absorbs the fixed prefactor in the exponent. It covers both boundaries from $L=3$ onwards.

- [`Mixing.exponentialUpper`](../TFIMCKG/Unconditional/Mixing/Ordered.lean#L57) → [`tfim_exponential_rates_proof`](../TFIMCKG/NewResults/Providers/K3.lean#L18)

## Check the definitions

The type of [`tfim_mixing_2d`](../TFIMCKG/Unconditional/Mixing/Main.lean#L21) refers to [`tfimThermalCriticalCoupling`](../TFIMCKG/FieldCutPhaseBoundary.lean#L34) and [`Mixing.mixingTime`](../TFIMCKG/Unconditional/Mixing/Time.lean#L24). The latter uses [`Mixing.Mixed`](../TFIMCKG/Unconditional/Mixing/Time.lean#L16), whose definition refers to the [Hamiltonian](../TFIMCKG/Hamiltonian.lean#L21), [Pauli proposals](../TFIMCKG/Gaussian.lean#L92), [Gibbs state](../TFIMCKG/Gibbs.lean#L26), [trace norm](../TFIMCKG/TraceMixing.lean#L243) and [evolution of an initial state](../TFIMCKG/TraceMixing.lean#L154). The evolution connects to the generator along this path.

[`gaussianStateEvolution`](../TFIMCKG/TraceMixing.lean#L154) → [`gaussianUnweightedVectorGenerator`](../TFIMCKG/TraceMixing.lean#L146) → [`gaussianGeneratorLinearMap`](../TFIMCKG/GaussianLinearity.lean#L119) → [`gaussianGenerator`](../TFIMCKG/Gaussian.lean#L82)

## Check the evidence

The [reference checker](check_paths.py) reads the exported proof terms directly. It follows 16 proof paths and eight paths starting at the type of the main theorem. These are the same paths reported by the [Lean audit](../TFIMCKG/Unconditional/CheckDependencies.lean.txt). The [saved report](ProofPaths.json) includes the intermediate steps and exact counts. Both export orders produced the same report.

* The explicit theorem reaches 97,347 declarations. The exported file contains 98,327 declarations. The other 980 are recursors included with the inductive blocks.
* The value defining the independent statement reaches 42,353 declarations. Its reference graph agrees with the one from the standalone mathlib build, including all 16 auxiliary proofs generated for that definition.
* The production theorem reaches 97,275 declarations. This agrees with the separate Lean traversal of the source build. The latter identifies 20,027 project declarations in 2,188 modules.

The graph check identifies references. Lean, Nanoda and Lean4Lean separately checked the proof terms. Matching the formal statement with the TeX still requires mathematical review.

## Seven local tests and eleven proof replays

[The local tests](Components.lean.txt) import just six mathlib modules. They compare seven ingredients from the independent statement against modified versions. Each row is a separate Lean theorem.

| Ingredient | Test |
| --- | --- |
| Exchange sign | The all-up diagonal energy on a free two-by-two square is lower with the ferromagnetic sign than with the opposite sign at $K=1$, $g=0$. |
| Boundaries | Coordinates 0 and 2 in a row of length three are neighbors only under the periodic convention. Swapping the flag reverses both outcomes. |
| Transverse field | On one site with $g=1$, flipping the field sign changes the spin-flip matrix entry from $-1$ to $+1$. |
| Longitudinal field | For one up spin at $K=g=0$ and $v=1$, the diagonal entry changes from $-1$ to $+1$. |
| Fourier prefactor | Changing the numerator 2 to 1 strictly reduces the coefficient. |
| Frequency shift | At frequency 1 the specified Gaussian weight is strictly smaller than the weight with the opposite shift. |
| Clock | For a nonzero continuous linear generator and positive time, doubling the time changes the argument of the exponential. |

The [test driver](check_components.py) checks the snippets against the [published variant list](../TFIMCKG/Unconditional/sensitivity.py), replays the examples in Lean and exports them for three proof checkers. It also compiles the unmodified final theorem once and checks it before and after eleven other substitutions to the separate statement. Only a kernel type mismatch at `TFIMCKG.Reader.explicitSquare` counts as a rejection.

All 18 substitutions changed the expression in [Stage 20](../TFIMCKG/Unconditional/Stage20.txt). In this supplement, eleven gave a kernel mismatch. On the seven remaining substitutions the direct replay experiment reached a time or memory limit. Those seven use the local comparisons above. A mismatch rejects the particular proof term. A local comparison distinguishes the listed quantities. Neither test rules out a different proof of a modified theorem.

## Reproduce the checks

Use the pinned toolchain, Python 3 and the dependencies described in [the project instructions](../README.md). From the checkout root, choose a new output directory for the explicit proof and run

```sh
python3 -B TFIMCKG/Unconditional/statement.py --fresh --out explicit-proof
python3 -B docs/check_paths.py explicit-proof
python3 -B docs/check_components.py
```

The second command checks the graph, including every reference in each of the named chains. If available, pass `--audit path/to/output.txt` to compare with saved output from `verify.py --pinned --full --fresh`. Passing `--out report.json` writes a new copy of the path report. The third command creates and removes temporary source files. Pass `--local-only` for just the seven comparisons or `--out new-folder` to retain the component proof export. See [the audit record](Stage21.txt) for tool versions, hashes and diagnostics.
