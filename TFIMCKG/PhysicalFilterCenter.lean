module
public import TFIMCKG.PhysicalSweepRayleigh
/-! # True-vacuum centering error of a product of cut contractions -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
variable {L r : ℕ} {I : Type*}

theorem contraction_sweep_center (q : I→TFIMCellOp L) (Ω : TFIMCellHilbert L) {η : ℝ}
    (hq : ∀i,0≤q i ∧ ‖q i‖≤1) (he : ∀i,‖q i Ω-Ω‖≤η) (l : List I) :
    let T := (l.map q).prod
    ‖T‖≤1 ∧ ∀ v, ‖inner ℂ Ω (T v)-inner ℂ Ω v‖ ≤ (l.length:ℝ)*η*‖v‖ := by
  induction l with
  | nil => exact ⟨by simp,by simp⟩
  | cons i l ih =>
    let U := (l.map q).prod
    have hU : ‖U‖≤1 := ih.1
    refine ⟨(norm_mul_le ..).trans ((mul_le_mul (hq i).2 hU (norm_nonneg _) zero_le_one).trans_eq (one_mul _)),?_⟩
    intro v
    have hv : ‖U v‖≤‖v‖ := ((U.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans_eq (one_mul _)))
    have hself : inner ℂ (q i Ω) (U v)=inner ℂ Ω (q i (U v)) := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hq i).1.isSelfAdjoint Ω (U v)
    have e : ‖inner ℂ Ω (q i (U v))-inner ℂ Ω (U v)‖ ≤ η*‖v‖ := by
      rw [←hself,←inner_sub_left]
      exact (norm_inner_le_norm ..).trans (mul_le_mul (he i) hv (norm_nonneg _) ((norm_nonneg _).trans (he i)))
    change ‖inner ℂ Ω (q i (U v))-inner ℂ Ω v‖≤_
    exact (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ Ω (U v)) _).trans
      ((add_le_add e (ih.2 v)).trans_eq (by simp; ring))

theorem tfim_cut_sweep_center_at (K g B η : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (c : List (List (SpinCellLabel L r)))
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤η) :
    let T := tfimCutSweep b hr hL K g B c
    let Ω := tfimGaussianGibbsVector L b K g
    ‖T‖≤1 ∧ ∀ v, ‖inner ℂ Ω (T v)-inner ℂ Ω v‖≤(c.flatten.length:ℝ)*η*‖v‖ := by
  let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
  let f := fun u => physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
  let Ω := tfimGaussianGibbsVector L b K g
  apply contraction_sweep_center q Ω (fun i => ⟨(h i).1,(h i).2.1⟩) _ c.flatten
  intro i
  have hh : Ω=f i Ω := (physicalFullCellUpdate_gibbsVector hr hL i b K g k).symm
  calc
    ‖q i Ω-Ω‖ = ‖(f i-q i) Ω‖ := by rw [norm_sub_rev]; exact congrArg (fun v => ‖v-q i Ω‖) hh
    _ ≤ ‖f i-q i‖*‖Ω‖ := (f i-q i).le_opNorm Ω
    _ ≤ η := by rw [show ‖Ω‖=1 from tfimGaussianGibbsVector_unit b K g,mul_one]; exact (h i).2.2
end TFIMCKG
