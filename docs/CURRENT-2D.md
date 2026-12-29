# The 2D mixing theorem in the current manuscript

The target is [Theorem 1.1 of arXiv:2612.38475v1](https://arxiv.org/abs/2612.38475v1), p. 4, lines 207–215 of the supplied `main.tex`. The comparison used the TeX with SHA-256 `52301cae55da1ee324cee5227bfa934dfc01f7de88586ad0e56f35452ca9f0de`. The December 14 manuscript called the corresponding result Theorem 1.3.

[The five-bound theorem](../TFIMCKG/Unconditional/Mixing/Main.lean) has no outer parameters. Its five clauses quantify over the field and coupling with the stated sign and phase restrictions. All constants and large-size cutoffs precede the size, boundary and tolerance quantifiers. The hypotheses $K\ge0$ and $g\ge0$ follow the convention $K=\beta J$, $J\ge0$, $g=\beta|h|$ in Section 2.5.

For a direct check, [Manuscript.lean.txt](../TFIMCKG/Unconditional/Manuscript.lean.txt) states the five conclusions together with the Pauli Hamiltonian, the three proposals and the Gaussian integral for the generator. The same generator occurs in the matrix exponential used to define the mixing time. The theorem also spells out the nested thermal limits, Gibbs normalization by the complex trace, and trace of the positive square root. Its only outer hypotheses are the signs of $K$ and $g$. Run it from the repository root after the build.

```sh
lake build +TFIMCKG.Unconditional.Correspondence.Square:olean
probe=$(mktemp -d)/Manuscript.lean
cp TFIMCKG/Unconditional/Manuscript.lean.txt "$probe"
lake env lean "$probe"
```

The [certificate script](../TFIMCKG/Unconditional/certificate.py) exports the elaborated proof of `TFIMCKG.Reader.square` and every dependency. The [verification record](../TFIMCKG/Unconditional/Stage19.txt) includes results from Lean and Nanoda. The manuscript and the formula transcription are compared by inspection. The two checkers verify the formal statements and their proofs.

## What the quantities mean

| TeX lines | Manuscript quantity | Checked identification |
| --- | --- | --- |
| 425–450 | Equations (2.1)–(2.3), dimensionless sampler | [Sampler](../TFIMCKG/Unconditional/Correspondence/Sampler.lean) uses the Fourier constant $(2/\pi)^{1/4}/\sqrt{2\pi}$, the weight $e^{-(\omega+1)^2/2}$ and the signed energy difference divided by 4 in the coherent term. The integrands are integrable. The trace-adjoint test includes the opposite commutator sign. |
| 451 | Extensive Pauli normalization | [Clock](../TFIMCKG/Unconditional/Correspondence/Clock.lean) proves $\sum S^*S=3L^2 I$. Dividing each proposal by $\sqrt{3L^2}$ divides the entire generator by $3L^2$ and multiplies the time by that factor. |
| 508–514 | Definition 2.4, KMS gap | [GapForm](../TFIMCKG/Unconditional/Correspondence/GapForm.lean) identifies both Rayleigh quotients, proves reality, positivity and attainment, and uses the complex centering condition. |
| 515–536 | Definition 2.5, ordinary MLSI | [Dissipation](../TFIMCKG/Unconditional/Correspondence/Dissipation.lean) identifies entropy production with the right derivative with a minus sign. [Optimal](../TFIMCKG/Unconditional/Correspondence/Optimal.lean) proves a largest nonnegative rate. Production is tested on faithful inputs. Decay includes singular states. |
| 549–555 | Worst-case mixing time | [Definitions](../TFIMCKG/Unconditional/Correspondence/Definitions.lean) expands the half Schatten 1-norm. [Hitting](../TFIMCKG/Unconditional/Correspondence/Hitting.lean) gives a maximum over all positive semidefinite trace-one states and a first qualifying time for every positive accuracy and volume. |
| 579–586 | Equation (2.10), Hamiltonian | [The interaction sum](../TFIMCKG/Unconditional/Correspondence/Sampler.lean) counts each unordered pair of distinct neighbors once. On the periodic squares of side 1 and 2 this agrees with the free pair set. |
| 587–600 | Definition 2.8, thermal threshold | [The threshold identity](../TFIMCKG/Unconditional/Correspondence/Definitions.lean) takes the free-box volume limit first, then the positive longitudinal field down to zero. The [state and limit tests](../TFIMCKG/Unconditional/CheckStatements.lean.txt) check existence and nonemptiness. |
| 1380–1415 | Trajectory law and update | [The product reference](../TFIMCKG/Unconditional/Correspondence/Reference.lean) uses independent fair starting signs and Poisson flips conditioned on even parity. [The update](../TFIMCKG/Unconditional/Correspondence/LocalUpdate.lean) and [the gap](../TFIMCKG/Unconditional/Correspondence/Trajectory.lean) use an entire trajectory per site at rate one. |

## Which inputs were proved

The [executable dependency trace](../TFIMCKG/Unconditional/CheckDependencies.lean.txt) imports just the final theorem module. It follows proof-body references separately from the definitions in the statement. The [trace output](../TFIMCKG/Unconditional/Stage19.txt) records the paths. The literature names below refer to the mathematical forms needed by this proof.

| Bound | Previously external inputs and present evidence |
| --- | --- |
| Rapid mixing below the threshold | [Subcritical susceptibility](../TFIMCKG/Unconditional/Sharpness/Free.lean), [Ding–Song–Sun single-site comparison](../TFIMCKG/Unconditional/DSS/SingleSite.lean), [single-pair entropy-flow bound](../TFIMCKG/Unconditional/CDL/SinglePair.lean) and [product Gross with constant $4\log 3$](../TFIMCKG/Unconditional/Gross/Main.lean). The one-site argument controls accuracy approaching one. |
| Critical lower | The [critical slowdown](../TFIMCKG/Unconditional/Mixing/Critical.lean) uses the finite-volume upper bound on the gap, includes $g=0$ and gives the stated $(\log L)^2$ denominator for $L\ge8$. |
| Critical upper | [The K4 provider](../TFIMCKG/NewResults/Providers/K4.lean) supplies the proved sharpness and DSS results. The [original K4 statement](../Drafts/K4.lean) is sealed at its frozen type. [The trajectory comparison and polynomial gap](../TFIMCKG/Unconditional/Correspondence/Rates.lean) give Theorem A.6 and the trajectory lower bound in Proposition A.9. |
| Ordered lower | [The ordered proof](../TFIMCKG/Unconditional/Ordered/Slowdown.lean) combines [plus-boundary convergence](../TFIMCKG/Unconditional/Plus/Limit.lean), [countable agreement](../TFIMCKG/Unconditional/Agreement/Limits.lean), [moving pairs](../TFIMCKG/Unconditional/Unique/UpperPair.lean), [simultaneous uniqueness](../TFIMCKG/Unconditional/Upper/Uniqueness.lean) and [finite GHS](../TFIMCKG/Unconditional/GHS/Finite.lean). |
| Exponential upper | [The whole-square estimate](../TFIMCKG/NewResults/Providers/K3.lean) holds at every $K\ge0$, $g>0$. [The time bound](../TFIMCKG/Unconditional/Mixing/Ordered.lean) specializes to quarter error for $L\ge3$. |

## How the estimates give the five time bounds

Write $N=L^2$, let $\lambda$ be the Gaussian KMS gap and let $m$ be the smallest eigenvalue of the Gibbs state. At fixed couplings, the entropy of any input relative to the Gibbs state and $\log(1/m)$ are both at most $N(\log 2+4K+2g)$. The proof uses the full state space, including rank-deficient inputs.

* **Below the threshold**, a positive MLSI rate $a$ works at every size. The time bound contains $a^{-1}\log(1+N(\log 2+4K+2g))$ and $2a^{-1}\log(1/\varepsilon)$. This gives the logarithmic bound for $L\ge 2$. At $L=1$, $\log L=0$. The [one-site proof](../TFIMCKG/Unconditional/Mixing/Initial.lean) controls the distance at time zero strictly below one, which handles $\varepsilon$ arbitrarily close to one.
* **For both lower bounds**, one pure state has distance at least $e^{-\lambda t}/2$ for every $t\ge 0$. Thus $T(1/4)\ge (\log 2)/\lambda$. The critical gap is at most $A\log^2(L+2)/L^2$ and $\log(L+2)\le 2\log L$ for $L\ge8$. In the ordered phase the gap is exponentially small in $L$. A smaller positive exponent absorbs the fixed prefactor for sufficiently large squares.
* **For the critical upper bound**, the trajectory gap is at least an inverse polynomial in $L+2$. The Gaussian gap is bounded below by a positive constant times a fixed power of $\min(1,\lambda_{\rm traj})/(N+2)$. This remains an inverse polynomial. Passing to time costs a factor bounded by a constant times $N+\log(1/\varepsilon)$ for $\varepsilon\le1/2$. Monotonicity supplies larger tolerances. The [small periodic boxes](../TFIMCKG/Unconditional/Mixing/Critical.lean) have the same pair sets as the corresponding free boxes.
* **For the exponential upper bound**, comparison on the whole square gives $\lambda\ge e^{-C(L+1)}$ at all nonnegative couplings and positive transverse field. The cost of converting to quarter-error time can be absorbed into an exponential with a larger constant. The lower and upper ordered exponents may differ.

## Rates and constants

The [six conversions](../TFIMCKG/Unconditional/Correspondence/Square.lean) specialize the current Proposition 2.7, lines 557–574, to this sampler. In item (ii), a [single rank-one projector](../TFIMCKG/Unconditional/Correspondence/Pure.lean) witnesses the lower bound for every nonnegative time. In (iv) the cost bound includes arbitrary states. In (v)–(vi) $m$ is the [least eigenvalue](../TFIMCKG/Unconditional/Correspondence/Floor.lean) of the actual Gibbs state. The [conversion proof](../TFIMCKG/Unconditional/Correspondence/Conversions.lean) gives
$$\frac{\lambda}{2(2+\log(1/m))}\le\alpha\le2\lambda.$$
The December 14 draft had an extra factor $\pi$ in the lower estimate. The supplied TeX uses constant one in (2.9) and the displayed coefficient in Proposition 2.7(vi). The stronger historical constant remains unclaimed.

The [optimal-rate results](../TFIMCKG/Unconditional/Correspondence/Optimal.lean) include the square-lattice estimates of Theorems 2.10 and 2.11 and Corollary 2.12, lines 613–641. The detailed upper clocks hold for free $L\ge1$ and periodic $L\ge3$. For the polynomial bound (2.11), $0<\varepsilon\le1/2$. For Corollary 2.12, $0<\varepsilon<1$. The informal polynomial bound extends to both boundaries at every $L\ge1$ and all $0<\varepsilon<1$.

## Limits of the claim

The two-dimensional bounds are the endpoint of this audit. The disordered estimate in dimensions above two, the separate strong LPPL statements of Theorems 2.9 and 2.13, a uniform rapid-mixing result at $g=0$, and the exact critical exponent remain outside its scope. The source inventory includes alternative arguments and statements beyond these conclusions.

Some arguments take a different route from the printed proof. For example, the disordered proof first moves from the maximally mixed reference to the on-site transverse field, then increases the spatial coupling. The manuscript starts the path at the on-site field. The proof of the trajectory comparison uses discrete approximations and a finite exit estimate. Endpoint verification leaves a separate question about each intermediate assertion of the printed derivation.
