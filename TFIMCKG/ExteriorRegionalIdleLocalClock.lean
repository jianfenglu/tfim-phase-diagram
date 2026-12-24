module
public import TFIMCKG.ExteriorRegionalIdleWordClock
public import TFIMCKG.ExteriorClockExponentialBudget

/-! Physical Weyl coefficients pay only for the active region, while the
faithful input can couple arbitrarily to the idle register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]

theorem exterior_regional_idle_all_local_clock (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (J : SpinCutMatrix (Site L)→⋆ₐ[ℂ]Matrix a a ℂ) (hJ : Function.Injective J)
    (r : FaithfulDensityMatrix a) (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1) {W w : ℝ}
    (hW : 0≤W) (hw : 0<w) (hw₁ : w≤1) :
    let Q := J (hamiltonian L b K g)
    let p := fun j=>J (exteriorTFIMRegionalProposal L B j)
    cutHSNorm (exteriorMismatchLinear Q r t (J X)) ≤ (4:ℝ)^B.card*
      (2*exteriorClockWordError B.card K g W w+
        Real.sqrt ((exteriorClockStripConstant t)^2 * exteriorClockWordEnergyPrice B.card W *
          gaussianParentForm Q p (CFC.sqrt r.matrix)/(2*w))) := by
  classical
  intro Q p
  let D := exteriorMismatchLinear Q r t
  let E := gaussianParentForm Q p (CFC.sqrt r.matrix)
  let C := 2*exteriorClockWordError B.card K g W w+
    Real.sqrt ((exteriorClockStripConstant t)^2*exteriorClockWordEnergyPrice B.card W*E/(2*w))
  have hE : 0≤E := gaussianParentForm_nonneg ..
  have hC : 0≤C := add_nonneg (mul_nonneg (by norm_num) (exterior_clockWordError_nonneg _ _ _ _ hw.le))
    (Real.sqrt_nonneg _)
  rw [←spinEmbedInterior_range] at hX
  obtain ⟨A,rfl⟩ := hX
  let T (a d : SpinConfig B) := J (spinEmbedInterior B (exteriorWeyl a d))
  let k (a d : SpinConfig B) := exteriorWeylCoefficient A a d
  have hex : J (spinEmbedInterior B A)=∑a : SpinConfig B,∑d : SpinConfig B, k a d • T a d := by
    have h := congrArg (fun M=>J (spinEmbedInterior B M)) (exterior_weyl_expansion A)
    simpa only [map_sum,map_smul,k,T] using h
  have hword (a d : SpinConfig B) : cutHSNorm (D (T a d))≤C := by
    have hT := exterior_spinEmbedInterior_weyl B a d
    obtain ⟨z,hz,m,hm,q,hq⟩ := exterior_subWeyl_proposal_word L B
      (exteriorMaskExtension B a) (exteriorMaskExtension B d)
    change cutHSNorm (D (J (spinEmbedInterior B (exteriorWeyl a d))))≤C
    rw [hT,hq,map_smul,map_list_prod,List.map_ofFn,Function.comp_def,map_smul,
      exterior_cutHSNorm_smul,hz,one_mul]
    have h := exterior_regional_idle_word_clock L B b K g t J hJ q r hW hw hw₁
    apply h.trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold exteriorClockWordError
      have he := exterior_clockTruncError_nonneg K g W
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) he)
        (pow_le_pow_right₀ (by linarith only [he]) hm) (by positivity) (by positivity)) le_rfl
    · apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exterior_clockWordEnergyPrice_mono hm W)
          (sq_nonneg _)) hE) (by positivity)
  change cutHSNorm (D (J (spinEmbedInterior B A)))≤(4:ℝ)^B.card*C
  rw [hex,map_sum]
  apply (cutHS_finite_sum _).trans
  calc
    _ ≤ ∑a : SpinConfig B,∑d : SpinConfig B,C := by
      apply Finset.sum_le_sum
      intro a _
      rw [map_sum]
      apply (cutHS_finite_sum _).trans
      apply Finset.sum_le_sum
      intro d _
      rw [map_smul,exterior_cutHSNorm_smul]
      exact mul_le_mul ((exterior_embedded_weyl_coeff_le B A a d).trans hXn) (hword a d)
        (cutHSNorm_nonneg _) (by norm_num : (0:ℝ)≤1) |>.trans_eq (one_mul _)
    _ = _ := by
      simp [SpinConfig,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul]
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
      ring

theorem exterior_regional_idle_local_modular_mismatch (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (J : SpinCutMatrix (Site L)→⋆ₐ[ℂ]Matrix a a ℂ) (hJ : Function.Injective J)
    (r : FaithfulDensityMatrix a) (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := J (hamiltonian L b K g)
    let p := fun j=>J (exteriorTFIMRegionalProposal L B j)
    cutHSNorm (exteriorMismatchLinear Q r t (J X)) ≤
      ζ+Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi* |t|)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)) := by
  intro Q p
  obtain ⟨hw,hw₁⟩ := exterior_clockTunedw_bounds B.card K g hζ hζ₁
  have hW := (exterior_clockTunedW_cutoff B.card K g hζ hζ₁).1
  have H := exterior_regional_idle_all_local_clock L B b K g t J hJ r X hX hXn hW hw hw₁
  refine H.trans ?_
  simp only [mul_add]
  exact add_le_add (exterior_clockTuned_error B.card K g hζ hζ₁)
    (exterior_clock_full_energy_price B.card K g t hζ hζ₁ (gaussianParentForm_nonneg ..))

end TFIMCKG
