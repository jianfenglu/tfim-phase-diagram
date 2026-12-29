module
public import TFIMCKG.Unconditional.Gross.Gram
public import TFIMCKG.Unconditional.Gross.Weights
public import TFIMCKG.ExteriorTiltedWeylNumberBasis

/-! A dimension-independent two-to-four contraction in the actual product
basis, using the unnormalized Hilbert–Schmidt norm of the project. -/

public section
namespace TFIMCKG.Gross
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {s : Type*} [Fintype s] [DecidableEq s]

private theorem normalized_pair (x y : SpinConfig s × SpinConfig s) :
    let E := gaussianVectorizeEquiv (SpinConfig s)
    let M (i : SpinConfig s × SpinConfig s) := E.symm (exteriorTiltWeylONB i)
    ∃ c : ℂ, ‖c‖ = exteriorTiltWeylScale s ∧ (M x)ᴴ * M y =
      c • M (exteriorSpinXor x.1 y.1, exteriorSpinXor x.2 y.2) := by
  intro E M
  have hM (i : SpinConfig s × SpinConfig s) :
      M i = (exteriorTiltWeylScale s : ℂ) • exteriorWeyl i.1 i.2 := by
    unfold M
    rw [exterior_tilt_weyl_onb_eval, exteriorTiltWeylVector, ← map_smul]
    exact E.symm_apply_apply _
  let q := exteriorWalsh x.2 (fun i => !(x.1 i ^^ y.1 i))
  refine ⟨(exteriorTiltWeylScale s : ℂ) * q, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, exterior_walsh_norm, mul_one]
    exact abs_of_nonneg (by unfold exteriorTiltWeylScale; positivity)
  · simp only [hM, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, weyl_adj_mul, smul_smul]
    unfold q
    congr 1
    ring

/-- In project normalization the contracted fourth moment is at most the
inverse dimension, including on an empty register. -/
theorem product_fourth_moment {L : ℕ} (u v : ExcConfig (Site L) → ℂ)
    (hu : ∑ z, ‖u z‖^2 = 1)
    (hv : ∀ z, ‖v z‖ = ‖u z‖ * Real.exp (-((excitationSites z).card * Real.log 3))) :
    let E := gaussianVectorizeEquiv (SpinConfig (Site L))
    let X := ∑ z, v z • E.symm (exteriorTiltProductONB (Site L) z)
    ‖E (Xᴴ * X)‖^2 ≤ (Fintype.card (SpinConfig (Site L)) : ℝ)⁻¹ := by
  intro E X
  let B := exteriorTiltWeylONB (s := Site L)
  let e := exteriorTiltProductLabel (Site L)
  let M (x : SpinConfig (Site L) × SpinConfig (Site L)) := E.symm (B x)
  have hd := damped_mass e (fun z i => (exterior_tilt_product_label_zero z i).mpr) u v hu hv
  have hs : 0 ≤ exteriorTiltWeylScale (Site L) := by unfold exteriorTiltWeylScale; positivity
  have h := gram_bound M B (fun x => E.apply_symm_apply _) hs normalized_pair
    (fun x => v (e.symm x)) hd
  have he : (∑ x, v (e.symm x) • M x) = X := by
    rw [← e.sum_comp]
    simp only [e, Equiv.symm_apply_apply, X, M, B, exteriorTiltProductONB,
      OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  dsimp only at h
  rw [he] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [exteriorTiltWeylScale, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end TFIMCKG.Gross
