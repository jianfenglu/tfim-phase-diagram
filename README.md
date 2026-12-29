# Lean verification of Gaussian CKG mixing for the 2D transverse-field Ising model

Companion to *Mixing of quantum Gibbs samplers across the phase transition of the transverse-field Ising model*, by Hongrui Chen, Zhiyan Ding, and Jianfeng Lu. This release is pinned to [arXiv:2612.38475v1](https://arxiv.org/pdf/2612.38475v1), the 191-page submitted manuscript. See [the manuscript and source pins](docs/verification/manuscript.json) and [the theorem crosswalk](docs/verification/SCOPE.md).

> **Lean update (December 2026).** The latest Lean development proves all five two-dimensional mixing bounds in Theorem 1.1 for free and periodic squares, under the stated physical parameter conditions and without external mathematical hypotheses. The theorem is `TFIMCKG.tfim_mixing_2d`; its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The source snapshot in this repository is the earlier release described below.

In this snapshot, explicit literature inputs are hypotheses in the Lean statements, not Lean axioms. The general $d\geq2$ disordered-phase theorem is not certified by this release.

| arXiv v1 manuscript | Lean entry point | Scope |
| --- | --- | --- |
| Theorem 1.1(i), two dimensions | [Disordered entropy estimates](TFIMCKG/ExteriorDisorderedEntropyFromStandardDSS.lean) | Uniform MLSI and entropy decay at positive field, from BG sharpness, finite single-site DSS, the rank-free CDL pair bound, and normalized product Gross. |
| Theorems 1.1(ii) and 2.10(i) | [Critical slowdown](TFIMCKG/CriticalTFIMDarkRates.lean) | Critical KMS-gap upper bound, for $g\geq0$, $L\geq8$, and both boundaries; no BG or DSS premise. |
| Theorems 1.1(ii) and 2.11 | [K4′](Drafts/K4Prime.lean), [K8](Drafts/K8.lean), [K9](Drafts/K9.lean), [K5](Drafts/K5.lean) | Critical polynomial upper mixing bound at $g>0$ from BG and DSS. The explicit K4′ trace bound has $0<\varepsilon\leq1/2$; larger errors can use monotonicity. No unconditional K4 proof is included. |
| Theorems 1.1(iii), 2.10(ii), and Corollary 2.12 | [K6](Drafts/K6.lean), [K3](Drafts/K3.lean) | Ordered slowdown uses the explicit ordered BG registration/agreement/comparison and finite Ising GHS premises. The exponential upper mixing bound is verified without those inputs for $K\geq0, g>0$. |
| Proposition 2.7(v)–(vi) | [K1](Drafts/K1.lean), [K2](Drafts/K2.lean) | Trace bound includes singular density matrices. The verified faithful-state MLSI coefficient is `λ / (2 * (2 + log (1/m)))`; this matches the no-π coefficient in arXiv v1 Proposition 2.7(vi). |

## Reproduce

Install Elan and Python 3. Run from the top level:

```sh
lake exe cache get
python3 scripts/verify_release.py --source-only
python3 scripts/verify_release.py
# Optional: build every library module, traverse the full axiom closure,
# and replay all eight sealed endpoints:
python3 scripts/verify_release.py --full
```

The code uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The historical clean build compiled 2,321 library modules and replayed eight sealed modules. The [endpoint audit](docs/verification/VerifiedEndpoints.txt) covers 17 declarations, and the [closure audit](docs/verification/ReleaseClosure.txt) reports only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

The manuscript PDF is not bundled. To check your copy against the pin, pass `--pdf /path/to/manuscript.pdf` to the source check.
