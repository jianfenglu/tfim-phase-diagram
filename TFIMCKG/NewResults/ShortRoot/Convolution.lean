module

public import TFIMCKG.NewResults.ShortRoot.Defect
import Mathlib.Analysis.Convex.Cone.Extension

/-! Transfer of the integrated clock bound to the Schatten defect (L5788).
A supporting real functional reduces the matrix integral to a scalar one. -/

public section
namespace TFIMCKG
open MeasureTheory Submodule
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : ℕ} {s : ℝ} {Q : Matrix n n ℂ}

theorem shortRootClockDefect_smul (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (c : ℂ) :
    shortRootClockDefect m Q R (c • A) s = ‖c‖ * shortRootClockDefect m Q R A s := by
  refine le_antisymm (shortRootClockDefect_smul_le hm hs hQ R A c) ?_
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_mul]
    exact shortRootClockDefect_nonneg hm hs hQ _ _
  have h := shortRootClockDefect_smul_le hm hs hQ R (c • A) c⁻¹
  rw [inv_smul_smul₀ hc, norm_inv, ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mp h

private theorem dominated_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (d : E → ℝ)
    (hn : ∀ x, 0 ≤ d x) (ha : ∀ x y, d (x+y) ≤ d x + d y)
    (hs : ∀ (c : ℝ) x, d (c • x) = |c| * d x)
    {μ : Measure ℝ} {f : ℝ → E} {g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ t ∂μ, d (f t) ≤ g t) : d (∫ t, f t ∂μ) ≤ ∫ t, g t ∂μ := by
  let x := ∫ t, f t ∂μ
  change d x ≤ _
  by_cases hx : x = 0
  · have h0 := hs 0 x
    simp only [zero_smul, abs_zero, zero_mul] at h0
    rw [hx, h0]
    exact integral_nonneg_of_ae (hle.mono fun t h => (hn _).trans h)
  let coord := LinearEquiv.coord ℝ E x hx
  let p : E →ₗ.[ℝ] ℝ := ⟨span ℝ {x}, d x • coord.toLinearMap⟩
  have hp : ∀ y : p.domain, p y ≤ d y := by
    intro y
    change d x * coord y ≤ d y
    have he : coord y • x = (y : E) := LinearEquiv.coord_apply_smul ℝ E x hx y
    rw [← he, hs, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hn x)
  obtain ⟨F, he, hF⟩ := exists_extension_of_le_sublinear p d
    (fun c hc y => by rw [hs, abs_of_pos hc]) ha hp
  have heq : F x = d x := by
    have h := he ⟨x, mem_span_singleton_self _⟩
    change F x = d x * coord ⟨x, _⟩ at h
    rw [show coord ⟨x, _⟩ = 1 from LinearEquiv.coord_self ℝ E x hx, mul_one] at h
    exact h
  let L := F.toContinuousLinearMap
  rw [← heq]
  change L (∫ t, f t ∂μ) ≤ _
  rw [← L.integral_comp_comm hf]
  exact integral_mono_ae (L.integrable_comp hf) hg (hle.mono fun t h => (hF _).trans h)

/-- A Fourier multiplier with an integrable exponentially weighted clock
kernel acts on d with norm at most its weighted L¹ norm. -/
theorem shortRootClockDefect_convolution_le [Nonempty n] (hm : 0 < m) (hs : 0 ≤ s)
    (hQ : Q.IsHermitian) (R A : Matrix n n ℂ) {k : ℝ → ℂ}
    (hk : AEStronglyMeasurable k) (hw : Integrable fun t =>
      ‖k t‖ * Real.exp (2 * Real.pi * s * |t|)) :
    shortRootClockDefect m Q R (∫ t, k t • heisenbergTime Q A t) s ≤
      (∫ t, ‖k t‖ * Real.exp (2 * Real.pi * s * |t|)) * shortRootClockDefect m Q R A s := by
  have ht : Continuous (heisenbergTime Q A) := by
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heisenbergTime_cut Q A t).continuousAt
  have hi : Integrable (fun t => k t • heisenbergTime Q A t) := by
    apply (hw.mul_const ‖A‖).mono' (hk.smul ht.aestronglyMeasurable)
    filter_upwards with t
    change ‖k t • heisenbergTime Q A t‖ ≤ _
    rw [norm_smul, norm_heisenbergTime_spectral _ _ hQ]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
      (norm_nonneg _)
  rw [← integral_mul_const]
  refine dominated_integral (fun X => shortRootClockDefect m Q R X s)
    (shortRootClockDefect_nonneg hm hs hQ R) (shortRootClockDefect_add_le hm hs hQ R)
    ?_ hi (hw.mul_const _) ?_
  · intro c X
    rw [← Complex.coe_smul c, shortRootClockDefect_smul hm hs hQ, Complex.norm_real, Real.norm_eq_abs]
  · filter_upwards with t
    rw [shortRootClockDefect_smul hm hs hQ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (shortRootClockDefect_time_le hm hs hQ R A t) (norm_nonneg _)

private theorem shortRoot_heisenberg_self (Q : Matrix n n ℂ) (u : ℝ) :
    heisenbergTime Q Q u = Q := by
  have hc : Commute (NormedSpace.exp ((Complex.I*(u:ℂ)) • Q)) Q :=
    ((Commute.refl Q).smul_left _).exp_left
  rw [heisenbergTime, hc.eq, mul_assoc, ← exterior_exp_smul_add, neg_mul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

private theorem shortRoot_clock_derivative (Q A : Matrix n n ℂ) (t u : ℝ) :
    HasDerivAt (fun r : ℝ => heisenbergTime Q A (t*r))
      (((t : ℂ) * Complex.I) • heisenbergTime Q (Q*A - A*Q) (t*u)) u := by
  have h := (hasDerivAt_heisenbergTime_cut Q A (t*u)).scomp u
    ((hasDerivAt_id' u).const_mul t)
  have he : heisenbergTime Q (Q*A - A*Q) (t*u) =
      Q * heisenbergTime Q A (t*u) - heisenbergTime Q A (t*u) * Q := by
    rw [show heisenbergTime Q (Q*A - A*Q) (t*u) =
        heisenbergTime Q (Q*A) (t*u) - heisenbergTime Q (A*Q) (t*u) by
          simp only [heisenbergTime, mul_sub, sub_mul], heisenbergTime_mul,
      heisenbergTime_mul, shortRoot_heisenberg_self]
  rw [he, mul_smul, Complex.coe_smul]
  simpa only [mul_one, Function.comp_def] using h

/-- Direct clock primitive. This form avoids any division by a frequency
difference at zero or at a degenerate eigenvalue. -/
theorem shortRootClockDefect_sub_time_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (t : ℝ) :
    shortRootClockDefect m Q R (A - heisenbergTime Q A t) s ≤
      |t| * Real.exp (2 * Real.pi * s * |t|) * shortRootClockDefect m Q R (Q*A - A*Q) s := by
  let B := Q*A - A*Q
  let F (u : ℝ) := ((t : ℂ) * Complex.I) • heisenbergTime Q B (t*u)
  have hc : Continuous (heisenbergTime Q B) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_heisenbergTime_cut Q B u).continuousAt
  have hF : Continuous F := by
    unfold F
    exact (continuous_const (y := (t : ℂ) * Complex.I)).smul (hc.comp (show Continuous (fun u : ℝ => t*u) by fun_prop))
  have he : (∫ u in Set.Ioc (0 : ℝ) 1, F u) = heisenbergTime Q A t - A := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => shortRoot_clock_derivative Q A t u) (hF.intervalIntegrable 0 1)]
    simp [heisenbergTime]
  let a := |t| * Real.exp (2 * Real.pi * s * |t|) * shortRootClockDefect m Q R B s
  have ha : (∫ _ in Set.Ioc (0 : ℝ) 1, a) = a := by simp
  rw [← neg_sub, ← he, ← neg_one_smul ℂ, shortRootClockDefect_smul hm hs hQ,
    norm_neg, norm_one, one_mul]
  change _ ≤ a
  nth_rw 1 [← ha]
  refine dominated_integral (fun X => shortRootClockDefect m Q R X s)
    (shortRootClockDefect_nonneg hm hs hQ R) (shortRootClockDefect_add_le hm hs hQ R)
    ?_ (hF.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const (by simp)) ?_
  · intro c X
    rw [← Complex.coe_smul c, shortRootClockDefect_smul hm hs hQ,
      Complex.norm_real, Real.norm_eq_abs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    dsimp only [F, a]
    rw [shortRootClockDefect_smul hm hs hQ, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((shortRootClockDefect_time_le hm hs hQ R B (t*u)).trans ?_) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (shortRootClockDefect_nonneg hm hs hQ _ _)
    rw [abs_mul, abs_of_pos hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hu.2

/-- Recover the original proposal from a normalized real-time average
and a single weighted first moment. This provides the remainder bound
in L5788 directly using the kernel from L5777. -/
theorem shortRootClockDefect_recover (hm : 0 < m) (hs : 0 ≤ s)
    (hQ : Q.IsHermitian) (R A : Matrix n n ℂ) {k : ℝ → ℂ}
    (hk : Integrable k) (hn : (∫ t, k t) = 1)
    (hw : Integrable fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) :
    let F := ∫ t, k t • heisenbergTime Q A t
    shortRootClockDefect m Q R A s ≤ shortRootClockDefect m Q R F s +
      (∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) *
        shortRootClockDefect m Q R (Q*A - A*Q) s := by
  intro F
  have hc : Continuous (heisenbergTime Q A) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_heisenbergTime_cut Q A u).continuousAt
  have hi : Integrable (fun t => k t • heisenbergTime Q A t) := by
    apply (hk.norm.mul_const ‖A‖).mono' (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    filter_upwards with t
    change ‖k t • heisenbergTime Q A t‖ ≤ _
    rw [norm_smul, norm_heisenbergTime_spectral _ _ hQ]
  let G (t : ℝ) := k t • (A - heisenbergTime Q A t)
  have hg : Integrable G := by
    simp only [G, smul_sub]
    exact (hk.smul_const A).sub hi
  have he : (∫ t, G t) = A - F := by
    simp only [G, smul_sub]
    rw [integral_sub (hk.smul_const A) hi, integral_smul_const, hn, one_smul]
  refine le_trans (b := shortRootClockDefect m Q R F s +
    shortRootClockDefect m Q R (A - F) s) ?_ (add_le_add le_rfl ?_)
  · simpa only [add_sub_cancel] using shortRootClockDefect_add_le hm hs hQ R F (A - F)
  rw [← he, ← integral_mul_const]
  refine dominated_integral (fun X => shortRootClockDefect m Q R X s)
    (shortRootClockDefect_nonneg hm hs hQ R) (shortRootClockDefect_add_le hm hs hQ R)
    ?_ hg (hw.mul_const _) ?_
  · intro c X
    rw [← Complex.coe_smul c, shortRootClockDefect_smul hm hs hQ,
      Complex.norm_real, Real.norm_eq_abs]
  · filter_upwards with t
    dsimp only [G]
    rw [shortRootClockDefect_smul hm hs hQ, mul_assoc ‖k t‖, mul_assoc ‖k t‖]
    exact mul_le_mul_of_nonneg_left (shortRootClockDefect_sub_time_le hm hs hQ R A t)
      (norm_nonneg _)

end TFIMCKG
