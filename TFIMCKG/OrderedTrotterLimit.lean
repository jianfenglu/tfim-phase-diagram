module

public import TFIMCKG.OrderedTrotterSeam
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Fixed-volume Lie--Trotter convergence and the normalized quantum seam law. -/

@[expose] public noncomputable section

namespace TFIMCKG

open Filter NormedSpace
open scoped Topology BigOperators Matrix Matrix.Norms.Operator

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [CompleteSpace A] in
/-- Majorize the exponential series by the positive scalar exponential series. -/
private theorem norm_banach_exp_le (a : A) : ‖exp a‖ ≤ Real.exp ‖a‖ := by
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ (𝔸 := A), exp_eq_tsum ℝ (𝔸 := ℝ)]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) a)).trans
    (Summable.tsum_le_tsum (fun n => ?_) (norm_expSeries_summable' (𝕂 := ℝ) a)
      (expSeries_summable' (𝕂 := ℝ) ‖a‖))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le a n) (by positivity)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Telescoping in a noncommutative algebra; the exponential growth factor is
shared by both powers, not incurred independently at each step. -/
private theorem norm_pow_succ_sub_pow_succ_le (u v : A) (r : ℝ)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (k : ℕ) :
    ‖u ^ (k+1) - v ^ (k+1)‖ ≤ (k+1 : ℝ) * r ^ k * ‖u-v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr := (norm_nonneg u).trans hu
    have hid : u ^ (k+1+1) - v ^ (k+1+1) =
        (u ^ (k+1)-v ^ (k+1)) * v + u ^ (k+1) * (u-v) := by
      rw [pow_succ u (k+1), pow_succ v (k+1), sub_mul, mul_sub]
      abel
    rw [hid]
    calc
      _ ≤ ‖(u ^ (k+1)-v ^ (k+1)) * v‖ + ‖u ^ (k+1) * (u-v)‖ := norm_add_le _ _
      _ ≤ ((k+1 : ℝ)*r^k*‖u-v‖) * r + r^(k+1)*‖u-v‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul ih hv (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hu _)) (norm_nonneg _)))
      _ = _ := by push_cast; ring

/-- Tangent-path (bounded-generator Chernoff) product formula in a real
Banach algebra. Only the derivative *at zero* and the value at zero are
needed. The number of mesh steps need not equal the mesh denominator. -/
theorem tendsto_chernoff_pow_varying_steps (F : ℝ → A) (a : A) (hF0 : F 0 = 1)
    (hF' : HasDerivAt F a 0) (k : ℕ → ℕ) (T : ℝ)
    (hk : ∀ n, k n ≤ n+1)
    (htime : Tendsto (fun n : ℕ => (k n : ℝ) * ((n : ℝ)+1)⁻¹) atTop (𝓝 T)) :
    Tendsto (fun n : ℕ => F (((n : ℝ)+1)⁻¹) ^ k n) atTop (𝓝 (exp (T • a))) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let G := fun t : ℝ => exp (t • a)
  let t := fun n : ℕ => ((n : ℝ)+1)⁻¹
  let C := ‖a‖ + 1
  have d : HasDerivAt (fun s => F s - G s) (0 : A) 0 := by
    simpa [G, Pi.sub_def] using hF'.sub (hasDerivAt_exp_smul_const a (0 : ℝ))
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · change ((n : ℝ)+1)⁻¹ ≠ 0
      positivity
  have habs : ∀ n : ℕ, |(n : ℝ)+1| = (n:ℝ)+1 := fun n => abs_of_nonneg (by positivity)
  have slopeBound : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1) * ‖F (t n) - 1‖ < C := by
    have hs : Tendsto (fun n : ℕ => ((n:ℝ)+1) * ‖F (t n) - 1‖) atTop (𝓝 ‖a‖) := by
      simpa [Function.comp_def, slope_def_module, t, hF0, norm_smul, Real.norm_eq_abs, habs]
        using (hF'.tendsto_slope.comp ht).norm
    exact hs.eventually_lt_const (show ‖a‖ < C by dsimp [C]; linarith)
  have defect : Tendsto (fun n : ℕ => ((n:ℝ)+1) * ‖F (t n) - G (t n)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, slope_def_module, t, hF0, G, norm_smul,
      Real.norm_eq_abs, habs] using
      (d.tendsto_slope.comp ht).norm
  have scaled : Tendsto (fun n : ℕ => (((n:ℝ)+1) * ‖F (t n) - G (t n)‖) * Real.exp C)
      atTop (𝓝 0) := by simpa using defect.mul_const (Real.exp C)
  have hd : Tendsto (fun n : ℕ => ‖F (t n) ^ k n - G (t n) ^ k n‖)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ scaled
    filter_upwards [slopeBound] with n hnF
    have ht' : 0 < t n := by dsimp [t]; positivity
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hs (x : A) : ‖t n • x‖ = t n * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht'.le]
    have hF : ‖F (t n)‖ ≤ Real.exp (t n*C) := by
      have hinc : ‖F (t n) - 1‖ ≤ t n * C := by
        dsimp only [t]
        rw [← div_eq_inv_mul, le_div_iff₀ hn, mul_comm]
        exact hnF.le
      calc
        _ ≤ ‖F (t n) - 1‖ + ‖(1 : A)‖ := by simpa using norm_add_le (F (t n)-1) (1 : A)
        _ ≤ t n*C + 1 := by rw [norm_one]; linarith
        _ ≤ Real.exp _ := Real.add_one_le_exp _
    have hG : ‖G (t n)‖ ≤ Real.exp (t n*C) := by
      apply (norm_banach_exp_le _).trans
      rw [hs, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (show ‖a‖ ≤ C by dsimp [C]; linarith) ht'.le
    by_cases hz : k n = 0
    · simp [hz]
      positivity
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hjs : j + 1 ≤ n + 1 := by simpa [hj, Nat.succ_eq_add_one] using hk n
    have hjn : j ≤ n := Nat.le_of_succ_le_succ hjs
    have hfee : Real.exp (t n * C) ^ j ≤ Real.exp C := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right _ (show 0 ≤ C by dsimp [C]; positivity)).trans_eq (one_mul C)
      dsimp [t]
      rw [← div_eq_mul_inv, div_le_one hn]
      exact (by exact_mod_cast hjn : (j : ℝ) ≤ n).trans (by linarith)
    rw [hj, Nat.succ_eq_add_one]
    have hcast : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hjs
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul hcast hfee (by positivity) hn.le)
      (norm_nonneg (F (t n) - G (t n)))
    exact (norm_pow_succ_sub_pow_succ_le _ _ _ hF hG j).trans
      (hh.trans_eq (by ring))
  have hGexp : ∀ n, G (t n) ^ k n = exp (((k n : ℝ) * t n) • a) := by
    intro n
    dsimp only [G]
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hlim : Tendsto (fun n => G (t n) ^ k n) atTop (𝓝 (exp (T • a))) := by
    simp_rw [hGexp]
    exact exp_continuous.continuousAt.tendsto.comp (htime.smul_const a)
  simpa using ((tendsto_zero_iff_norm_tendsto_zero.mpr hd).add hlim)

/-- Tangent-path (bounded-generator Chernoff) product formula for a full mesh. -/
theorem tendsto_chernoff_pow (F : ℝ → A) (a : A) (hF0 : F 0 = 1)
    (hF' : HasDerivAt F a 0) :
    Tendsto (fun n : ℕ => F (((n : ℝ)+1)⁻¹) ^ (n+1)) atTop (𝓝 (exp a)) := by
  simpa using tendsto_chernoff_pow_varying_steps F a hF0 hF' (fun n => n+1) 1
    (fun _ => le_rfl) (by convert tendsto_const_nhds using 1; ext n; push_cast; field_simp)

/-- Arbitrary physical-time version of the tangent-path formula. -/
theorem tendsto_chernoff_pow_time (F : ℝ → A) (a : A) (hF0 : F 0 = 1)
    (hF' : HasDerivAt F a 0) (T : ℝ) :
    Tendsto (fun n : ℕ => F (T / ((n : ℝ)+1)) ^ (n+1)) atTop (𝓝 (exp (T • a))) := by
  have hsc : HasDerivAt (fun s : ℝ => T * s) T 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul T
  have hder : HasDerivAt (fun s : ℝ => F (T*s)) (T • a) 0 := by
    exact hF'.scomp_of_eq 0 hsc (by simp)
  simpa only [div_eq_mul_inv] using tendsto_chernoff_pow (fun s : ℝ => F (T*s))
    (T • a) (by simpa using hF0) hder

/-- A part of a full mesh converges at its limiting macroscopic time. -/
theorem tendsto_lieTrotter_exp_varying_steps (a b : A) (k : ℕ → ℕ) (T : ℝ)
    (hk : ∀ n, k n ≤ n+1)
    (ht : Tendsto (fun n : ℕ => (k n : ℝ) * ((n : ℝ)+1)⁻¹) atTop (𝓝 T)) :
    Tendsto (fun n : ℕ =>
      (exp (((n : ℝ)+1)⁻¹ • a) * exp (((n : ℝ)+1)⁻¹ • b)) ^ k n)
      atTop (𝓝 (exp (T • (a+b)))) := by
  apply tendsto_chernoff_pow_varying_steps (fun t : ℝ => exp (t • a) * exp (t • b)) (a+b)
    _ _ k T hk ht
  · simp
  · simpa [Pi.mul_def] using (hasDerivAt_exp_smul_const a (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const b (0 : ℝ))

/-- The fixed-algebra Lie--Trotter formula with no commutation assumption.
There is no assertion of an error estimate uniform in the algebra or its inputs. -/
theorem tendsto_lieTrotter_exp (a b : A) :
    Tendsto (fun n : ℕ =>
      (exp (((n : ℝ)+1)⁻¹ • a) * exp (((n : ℝ)+1)⁻¹ • b))^(n+1))
      atTop (𝓝 (exp (a+b))) := by
  apply tendsto_chernoff_pow (fun t : ℝ => exp (t • a) * exp (t • b)) (a+b)
  · simp
  · simpa [Pi.mul_def] using (hasDerivAt_exp_smul_const a (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const b (0 : ℝ))

end Banach

/-- Norm convergence of the *actual* finite Trotter weights to the
finite-volume TFIM Boltzmann weight, for either boundary condition and all
real couplings. -/
theorem tfimTrotterTransfer_pow_varying_steps_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (k : ℕ → ℕ) (T : ℝ) (hk : ∀ n, k n ≤ n+1)
    (ht : Tendsto (fun n : ℕ => (k n : ℝ) * ((n : ℝ)+1)⁻¹) atTop (𝓝 T)) :
    Tendsto (fun M => tfimTrotterTransfer L M b K g ^ k M) atTop
      (𝓝 (exp (T • (-hamiltonian L b K g)))) := by
  classical
  let D : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
    Matrix.diagonal (fun r => ((K * bondSum b r : ℝ) : ℂ))
  let X := (g : ℂ) • ∑ x : Site L, pauliX x
  have hDX : D + X = -hamiltonian L b K g := by
    unfold hamiltonian
    dsimp only [D, X]
    rw [neg_add]
    congr 1
    · ext i j
      by_cases h : i=j <;> simp [h]
    · simp
  have hstep (M : ℕ) : tfimTrotterTransfer L M b K g =
      exp (((M : ℝ)+1)⁻¹ • D) * exp (((M : ℝ)+1)⁻¹ • X) := by
    dsimp only [tfimTrotterTransfer, D, X]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← Matrix.diagonal_smul]
    congr 2
    · ext i j
      by_cases h : i=j <;> simp [h, Pi.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]; ring
    · ext i j
      simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        div_eq_mul_inv]
      ring
  simp only [hstep, ← hDX]
  exact tendsto_lieTrotter_exp_varying_steps D X k T hk ht

/-- Norm convergence of the *actual* finite Trotter weights to the
finite-volume TFIM Boltzmann weight, for either boundary condition and all
real couplings. -/
theorem tfimTrotterFiniteWeight_tendsto (L : ℕ) (b : Boundary) (K g : ℝ) :
    Tendsto (fun M => tfimTrotterFiniteWeight L M b K g) atTop
      (𝓝 (gibbsWeight (hamiltonian L b K g))) := by
  simpa [tfimTrotterFiniteWeight, gibbsWeight] using
    tfimTrotterTransfer_pow_varying_steps_tendsto L b K g (fun n => n+1) 1
      (fun _ => le_rfl) (by convert tendsto_const_nhds using 1; ext n; push_cast; field_simp)

/-- Positive-field finite-mesh Edwards--Sokal seam probabilities converge
to the true longitudinal Born probabilities of the finite quantum Gibbs
state. Normalization is by the actual trace, whose limit is strictly positive. -/
theorem fkTrotterSeamMass_tendsto_orderedGibbsMass (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (z : SpinConfig (Site L)) :
    Tendsto (fun M : ℕ =>
      fkJointSpinAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g)
        (fun s : FKTrotterVertex L M → Bool => if fkTrotterSeam s = z then (1 : ℝ) else 0))
      atTop (𝓝 (orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) z)) := by
  classical
  let Q := hamiltonian L b K g
  have hw := tfimTrotterFiniteWeight_tendsto L b K g
  have num : Continuous (fun A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ =>
      (A z z).re) := Complex.continuous_re.comp (continuous_apply_apply z z)
  have den : Continuous (fun A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  simp_rw [← tfimTrotterFiniteWeight_normalized_diag_eq_fkJoint L _ b K g hg z]
  have h := (num.continuousAt.tendsto.comp hw).div (den.continuousAt.tendsto.comp hw)
    (partitionFunction_pos Q (hamiltonian_isHermitian L b K g)).ne'
  rw [orderedGibbsMass, gibbsState, Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
    mul_comm, ← div_eq_mul_inv]
  exact h

/-- Finite disintegration of a joint expectation over a measured map. -/
theorem fkJointSpinAverage_eq_sum_fiber {V E S : Type*}
    [Fintype V] [Fintype E] [Fintype S] [DecidableEq S]
    (src dst : E → V) (J : E → ℝ) (m : (V → Bool) → S) (F : S → ℝ) :
    fkJointSpinAverage src dst J (fun s => F (m s)) =
      ∑ z, F z * fkJointSpinAverage src dst J (fun s => if m s = z then 1 else 0) := by
  classical
  unfold fkJointSpinAverage
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [mul_ite, ite_mul]

/-- At each fixed volume every function of the complete longitudinal seam,
not merely an individual entry, converges to its quantum Gibbs Born expectation.
Thus all fixed-volume seam events and bounded witness statistics are covered. -/
theorem fkTrotterSeamExpectation_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (F : SpinConfig (Site L) → ℝ) :
    Tendsto (fun M : ℕ =>
      fkJointSpinAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g) (fun s : FKTrotterVertex L M → Bool => F (fkTrotterSeam s)))
      atTop (𝓝 (∑ z, F z * orderedGibbsMass (hamiltonian L b K g)
        (hamiltonian_isHermitian L b K g) z)) := by
  classical
  simp_rw [fkJointSpinAverage_eq_sum_fiber _ _ _ fkTrotterSeam F]
  exact tendsto_finsetSum _ (fun z _ => tendsto_const_nhds.mul
    (fkTrotterSeamMass_tendsto_orderedGibbsMass L b K g hg z))

/-- Eventual finite-mesh estimates (in particular an Edwards--Sokal
geometric bound) on the bad-spin seam pass to the *same* bound on the
physical quantum bad mass, without loss of constants. -/
theorem orderedGibbsBadMass_le_of_eventually_seam (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (good : Set (SpinConfig (Site L))) (p : ℝ)
    (hm : ∀ᶠ M : ℕ in atTop,
      fkJointSpinAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g) (fun s : FKTrotterVertex L M → Bool =>
          orderedWitnessBadIndicator good (fkTrotterSeam s)) ≤ p) :
    orderedGibbsBadMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) good ≤ p := by
  classical
  have h := le_of_tendsto (fkTrotterSeamExpectation_tendsto L b K g hg
    (orderedWitnessBadIndicator good)) hm
  convert h using 1
  unfold orderedGibbsBadMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ good <;> simp [orderedWitnessBadIndicator, hs]

end TFIMCKG
