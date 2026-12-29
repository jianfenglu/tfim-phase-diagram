# Gaussian CKG mixing for the two-dimensional TFIM

[**`TFIMCKG.tfim_mixing_2d`**](TFIMCKG/Unconditional/Mixing/Main.lean) proves all five two-dimensional bounds in Theorem 1.1 of [*Mixing of Quantum Gibbs Samplers Across the Phase Transition of the Transverse-Field Ising Model*](https://arxiv.org/abs/2612.38475v1) by Hongrui Chen, Zhiyan Ding and Jianfeng Lu. Each clause includes the physical assumptions on the couplings, volume and error. The theorem is unconditional in Lean: it has no external mathematical premises. The proof supplies the required sharpness and finite correlation inequalities. Its only logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Manuscript crosswalk](docs/CURRENT-2D.md) · [Proof stages](TFIMCKG/Unconditional/README.md) · [Build and kernel audit](TFIMCKG/Unconditional/Stage19.txt) · [Standalone statement audit](TFIMCKG/Unconditional/Stage20.txt) · [Proof guide](docs/PROOF-PATHS.md)

## The five bounds

Let $K,g\ge0$, $K_{\ast}=K_{\ast}(g,2)$ and let $T(\varepsilon)$ be the first time the half trace distance is at most $\varepsilon$ for every initial density matrix. The square has side $L$ and either free or periodic boundaries. All constants are uniform in the side length, boundary condition and accuracy at fixed couplings.

| Regime | Conditions | Conclusion |
| --- | --- | --- |
| [Disordered](TFIMCKG/Unconditional/Mixing/Disordered.lean) | $g>0$, $K<K_{\ast}$, $L\ge1$ | $T(\varepsilon)\le C(\log L+\log(1/\varepsilon))$ |
| [Critical lower](TFIMCKG/Unconditional/Mixing/Critical.lean) | $g\ge0$, $K=K_{\ast}$, $L\ge8$ | $T(1/4)\ge cL^2/(\log L)^2$ |
| [Critical upper](TFIMCKG/Unconditional/Mixing/Critical.lean) | $g>0$, $K=K_{\ast}$, $L\ge1$ | $T(\varepsilon)\le C(L+2)^C(1+\log(1/\varepsilon))$ |
| [Ordered lower](TFIMCKG/Unconditional/Mixing/Ordered.lean) | $g>0$, $K>K_{\ast}$, sufficiently large $L$ | $T(1/4)\ge e^{cL}$ |
| [Exponential upper](TFIMCKG/Unconditional/Mixing/Ordered.lean) | $g>0$, any $K\ge0$, $L\ge3$ | $T(1/4)\le e^{CL}$ |

Both accuracy-dependent bounds hold for $0<\varepsilon<1$. The [physical definitions](TFIMCKG/Unconditional/Correspondence/Square.lean) use the original Gaussian sampler at $\beta=1$ with the dimensionless Hamiltonian, all three on-site Pauli matrices and the extensive clock. Normalizing the proposals by $1/\sqrt{3L^2}$ multiplies the mixing time by $3L^2$.

The [critical rate theorem](Drafts/K4.lean) now has a proof at its original type. Five standalone theorems retain their original conditional signatures. [Nine applications](TFIMCKG/Unconditional/CheckSeals.lean.txt) check all standalone theorems with their required inputs supplied. The production library imports none of these standalone files.

## Read the complete statement in one file

The [standalone statement](TFIMCKG/Unconditional/MathlibStatement.lean.txt) imports only six mathlib modules. Its definition `TFIMCKG.Reader.paper` spells out the spin configurations, Hamiltonian, two limits, Gaussian sampler, trace distance, first mixing time and five bounds. The [proof](TFIMCKG/Unconditional/Explicit.lean.txt) establishes the proposition without any theorem arguments.

```lean
theorem TFIMCKG.Reader.explicitSquare : TFIMCKG.Reader.paper
```

The proof uses the project via [the reader’s theorem](TFIMCKG/Unconditional/Manuscript.lean.txt). The [Stage 20 verification record](TFIMCKG/Unconditional/Stage20.txt) includes checks of the definition’s value and the type and proof of the theorem. The [line guide](TFIMCKG/Unconditional/README.md) maps the definitions to the physical model.

## Verify a checkout

The checkout pins [Lean 4.35.0](lean-toolchain) and [mathlib](lake-manifest.json). Use Elan, Lake and Python 3. From the repository root run

```sh
lake exe cache get
python3 -B TFIMCKG/Unconditional/verify.py --pinned --full --fresh
```

This builds the whole library, compiles the nine standalone proofs, tests the statements, scans the dependencies and replays the aggregate from an empty kernel environment. Add `--each` for individual replay of every library module as well. The [Stage 21 audit](docs/Stage21.txt) traces the proof dependencies and tests the transcription without changing the theorem or its proof. For a portable proof, the [reader’s theorem](TFIMCKG/Unconditional/Manuscript.lean.txt) writes the Hamiltonian, Gaussian integral, nested limits, half trace distance and five conclusions together. The following command exports that theorem with its dependencies, replays the file in Lean and checks it again with Nanoda. It creates a new directory containing the export and the checker configuration. See the [reproduction notes](TFIMCKG/Unconditional/README.md) for the whole-library option.

```sh
python3 -B TFIMCKG/Unconditional/certificate.py --out square-proof --nanoda
```

The [audit](TFIMCKG/Unconditional/Stage19.txt) also covers a build from source without cached Lean objects for the project or any dependency. Its verification log matched the one made with cached dependencies. Across builds, some generated binder names changed in the export. The [comparison utility](TFIMCKG/Unconditional/compare.py) resolves the name tables and reports a digest that ignores binder labels. The [reproduction notes](TFIMCKG/Unconditional/README.md) include the hashes and the separate Lean4Lean check.

To check the standalone statement before importing the project and replay the attached proof, use a fresh output directory.

```sh
python3 -B TFIMCKG/Unconditional/statement.py --fresh --out explicit-proof
```

[The driver](TFIMCKG/Unconditional/statement.py) first exports the proposition with the project absent from the search path. It checks that every byte of that export begins the complete proof file, then runs Lean, Nanoda and Lean4Lean. It also tests the existence of an initial state with error above one quarter on the critical square at `L = 8`. Omit `--out explicit-proof` for the Lean-only checks.

For a shorter check of the main statement, run

```sh
lake build +TFIMCKG.Unconditional.Mixing.Main:olean
probe=$(mktemp -d)/Square.lean
cat > "$probe" <<'LEAN'
import TFIMCKG.Unconditional.Mixing.Main
#check TFIMCKG.tfim_mixing_2d
#print axioms TFIMCKG.tfim_mixing_2d
LEAN
lake env lean "$probe"
```

## Scope and history

This public source release targets [arXiv:2612.38475v1](https://arxiv.org/abs/2612.38475v1). The pinned source list and the verification commands above apply to the unconditional result.

The two-dimensional cases are the scope of this verification. The disordered result in higher dimensions, the general strong LPPL theorem, and the determination of an exact critical exponent remain outside it. The formal proof establishes the stated inequalities and uses alternative arguments in several places. It does not certify each step of every appendix.

The [earlier public source snapshot](https://github.com/jianfenglu/tfim-phase-diagram/tree/5f18ac176ffe5306699fa4218b8a60032ceabafb636649f97ab0bd5d516157f9) used explicit literature inputs for some results. The [current crosswalk](docs/CURRENT-2D.md) explains the numbering and their discharge in this release.
