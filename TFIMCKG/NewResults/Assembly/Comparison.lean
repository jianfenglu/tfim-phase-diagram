module

public import TFIMCKG.NewResults.Assembly.Radius
public import TFIMCKG.NewResults.Rods.Characterization
public import TFIMCKG.FieldCutPhaseBoundary

/-! Final step of the quantum comparison, Appendix L.2.7.
The only inputs are the two estimates on positive unit tests. -/

public section

namespace TFIMCKG

open scoped Matrix ComplexOrder InnerProductSpace

private theorem projection_deficit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - inner ℂ u v • u‖^2 = 1 - ‖inner ℂ u v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hv, hu, mul_one, inner_smul_right,
    ← inner_conj_symm v u, Complex.mul_conj]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

private theorem comparison_cost {γ C u D t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hC : 1 ≤ C) (ht : 0 ≤ t) (L : ℕ) (hu : u = ((L : ℝ)^2 + 2) / γ)
    (hd : γ * D^2 ≤ C * (L : ℝ)^2 * t^2) : D ≤ C*u*t := by
  have hu0 : 0 < u := by rw [hu]; positivity
  have hC0 : 0 < C := by linarith
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hγ]
    nlinarith [sq_nonneg (L : ℝ)]
  have hu2 : (L : ℝ)^2 ≤ γ*u := by
    rw [hu, mul_div_cancel₀ _ hγ.ne']
    linarith
  have h1 := one_le_mul_of_one_le_of_one_le hC hu1
  have h2 : C*u ≤ (C*u)^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hγ
  refine hd.trans ?_
  calc
    _ ≤ C * (γ*u) * t^2 := by gcongr
    _ = γ * (C*u) * t^2 := by ring
    _ ≤ γ * (C*u)^2 * t^2 := by gcongr
    _ = _ := by ring

/-- The two uniform positive-test estimates (L.13) and (L.14), specialized
to the same box, exponent and positive test. Constants may be increased
so one C ≥ 1 works in both. -/
@[expose] def TFIMRodPositiveTests (K g : ℝ) (hg : 0 < g) : Prop :=
  ∃ (c C s : ℝ) (r₀ : ℕ), 0 < c ∧ 1 ≤ C ∧ 0 < s ∧ 2*s ≤ 1 ∧
    ∀ (L : ℕ) (b : Boundary) (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
    ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      let v := gaussianVectorizeEquiv _ Y
      let S := tfimGaussianGibbsVector L b K g
      let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
      (∀ r : ℕ, r₀ ≤ r → 6*r < L →
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg *
          (1 - ‖inner ℂ S v‖^2) ≤
          C * (L : ℝ)^2 * (Real.exp (-c * r) + Real.exp (C * r) * q^s)^2) ∧
      ∃ z : ℂ, ‖v - z • S‖ ≤ Real.exp (C * ((L : ℝ) + 1)) * q^s

/-- The comparison from Appendix L.2.7 assumes only (L.13) and (L.14).
A zero rod gap gives a zero lower bound, so division is confined to the
positive branch. The factor 4 in each case is from the four positive parts. -/
theorem tfim_rod_comparison_of_inputs (g : ℝ) (hg : 0 < g)
    (ht : TFIMRodPositiveTests (tfimThermalCriticalCoupling g) g hg) :
    let K := tfimThermalCriticalCoupling g
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      a * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) p ≤
          tfimGaussianKMSGap L b K g := by
  intro K
  obtain ⟨c, C, s, r₀, hc, hC, hs, hs', test⟩ := ht
  obtain ⟨a, p, ha, hp, hr⟩ := polynomial_of_rod_radius hc hC hs r₀
  refine ⟨a, p, ha, hp, ?_⟩
  intro L b hadm
  have hL : 0 < L := by rcases hadm with h | h <;> omega
  let γ := rodHeatBathGap L b K g hL hg
  have hγ : 0 ≤ γ := (rodHeatBathGap_characterization L b K g hL hg).2.2.1
  have hγ' : γ ≤ 1 := (rodHeatBathGap_characterization L b K g hL hg).2.2.2.1
  have hd := (tfimGaussianKMSGap_characterization L b K g hL).1.le
  change a * (min 1 γ / ((L : ℝ)^2+2)) ^ p ≤ _
  rw [min_eq_right hγ']
  rcases hγ.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div, Real.zero_rpow hp.ne', mul_zero]
    exact hd
  let u := ((L : ℝ)^2+2)/γ
  have hu : 1 ≤ u := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (L : ℝ)]
  have hu0 : 0 < u := by linarith
  have hC0 : 0 < C := by linarith
  rw [show γ / ((L : ℝ)^2+2) = u⁻¹ from (inv_div ..).symm]
  apply hr L u _ hu hd
  · intro r hr₀ hrL
    apply tfim_gap_from_positive_distance_add L b K g hL hs hs' (by positivity)
      (by positivity)
    intro Y hY h1
    have he := (test L b hadm Y hY h1).1 r hr₀ hrL
    let S := tfimGaussianGibbsVector L b K g
    let v := gaussianVectorizeEquiv _ Y
    have hS : ‖S‖ = 1 := tfimGaussianGibbsVector_unit b K g
    rw [← projection_deficit S v hS h1] at he
    have hq := gaussianParentForm_nonneg (hamiltonian L b K g) (pauliProposals L) Y
    refine ⟨inner ℂ S v, ?_⟩
    rw [mul_assoc (C*u), ← mul_add]
    exact comparison_cost hpos hγ' hC (by positivity) L rfl he
  · apply tfim_gap_from_positive_distance L b K g hL hs hs' (Real.exp_pos _).le
    exact fun Y hY h1 => (test L b hadm Y hY h1).2

end TFIMCKG
