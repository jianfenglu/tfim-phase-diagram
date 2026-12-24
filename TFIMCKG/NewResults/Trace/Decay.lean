module

public import TFIMCKG.TraceMixing
import TFIMCKG.FaithfulRegionalEvolution
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Weighted semigroup decay, Proposition 2.6(v), p. 13.
Differentiate the squared norm after multiplying by the integrating factor. -/

public section

open scoped InnerProductSpace Matrix ComplexOrder
open NormedSpace
namespace TFIMCKG

private theorem norm_exp_decay_on_orbit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : V →L[ℂ] V) (v : V) (δ t : ℝ) (ht : 0 ≤ t)
    (h : ∀ s : ℝ, 0 ≤ s → let x := exp (s • A) v
      δ * ‖x‖^2 ≤ -(inner ℂ x (A x)).re) :
    ‖exp (t • A) v‖ ≤ Real.exp (-(δ * t)) * ‖v‖ := by
  let := InnerProductSpace.rclikeToReal ℂ V
  let f (s : ℝ) := exp (s • A) v
  let F (s : ℝ) := Real.exp (2 * δ * s) * ‖f s‖^2
  have hd (s : ℝ) : HasDerivAt f (A (f s)) s := by
    let E := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
    exact E.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)
  have hF (s : ℝ) : HasDerivAt F
      (Real.exp (2 * δ * s) * (2 * δ * 1) * ‖f s‖^2 +
        Real.exp (2 * δ * s) * (2 * inner ℝ (f s) (A (f s)))) s := by
    exact (((hasDerivAt_id' s).const_mul (2 * δ)).exp).mul (hd s).norm_sq
  have hanti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hF s).deriv, real_inner_eq_re_inner ℂ]
    have hs' : δ * ‖f s‖^2 ≤ -(inner ℂ (f s) (A (f s))).re :=
      h s (interior_subset hs)
    change _ + _ * (2 * (inner ℂ (f s) (A (f s))).re) ≤ (0 : ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left hs' (Real.exp_pos (2 * δ * s)).le]
  have hv := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h0 : f 0 = v := by simp [f]
  simp only [F, h0, mul_zero, Real.exp_zero, one_mul] at hv
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
  push_cast
  rwa [← mul_assoc]

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem gaussian_weighted_decay_of_rayleigh {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ i, (p i).IsHermitian) (δ t : ℝ) (ht : 0 ≤ t)
    (hgap : ∀ x, inner ℂ (gaussianVectorizeEquiv n (gibbsSqrt Q hQ)) x = 0 →
      δ * ‖x‖^2 ≤ -(inner ℂ x (gaussianVectorGenerator hQ p x)).re)
    (B : Matrix n n ℂ) (hb : B.trace = 0) :
    ‖gaussianStateWeightEquiv Q hQ (gaussianStateEvolution hQ p t B)‖ ≤
      Real.exp (-(δ * t)) * ‖gaussianStateWeightEquiv Q hQ B‖ := by
  have hcast (s : ℝ) : (s : ℂ) • (gaussianVectorGenerator hQ p).toContinuousLinearMap =
      s • (gaussianVectorGenerator hQ p).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) s _).symm
  rw [gaussianStateWeightEquiv_evolution, hcast]
  apply norm_exp_decay_on_orbit _ _ _ _ ht
  intro s hs
  apply hgap
  rw [← hcast, ← gaussianStateWeightEquiv_evolution,
    inner_gibbs_gaussianStateWeightEquiv, gaussianStateEvolution_trace hQ p hp hs, hb]

end TFIMCKG
