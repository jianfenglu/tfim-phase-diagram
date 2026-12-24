module

public import TFIMCKG.NewResults.Mask.Bonds
public import TFIMCKG.CriticalPinnedGhostGraph
import TFIMCKG.NewResults.Walls.Ghost

/-!
# Joint order of the finite Ising log partition in bonds and fields

In Appendix K.1 and K.2, pp. 146–147, L5533 and L5558, changing the induced
subgraph changes both its internal bonds and the available field insertions.
One ghost spin turns all fields into bonds, preserving pointwise meets and joins.
-/

public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V)

/-- The two choices of a free ghost spin give equal contributions by spin reversal.
This normalization identity holds for signed bonds and fields. -/
theorem fieldLogZ_ghostFieldGraph (J : E → ℝ) (a : V → ℝ) :
    fieldLogZ (ghostFieldGraphSrc s id) (ghostFieldGraphDst d) (Sum.elim J a) 0 =
      Real.log 2 + fieldLogZ s d J a := by
  let w := disorderedIsingWeight (ghostFieldGraphSrc s id) (ghostFieldGraphDst d) (Sum.elim J a) 0
  let e := (Equiv.sumArrowEquivProdArrow V Unit Bool).trans
    ((Equiv.refl (SpinConfig V)).prodCongr (Equiv.funUnique Unit Bool))
  have hz (b : Bool) : (∑ σ, w (e.symm (σ, b))) =
      Real.exp (fieldLogZ s d J (spin b • a)) := by
    rw [fieldLogZ, Real.exp_log (disorderedSpinNormalized_den_pos _
      (disorderedIsingWeight_pos s d J _))]
    refine Fintype.sum_congr _ _ fun σ => ?_
    change w (Sum.elim σ (fun _ => b)) = _
    simp only [w, disorderedIsingWeight, fkSpinWeight, Fintype.prod_sum_type,
      ghostFieldGraphSrc, ghostFieldGraphDst, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, id_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Real.exp_zero, mul_one, Real.exp_sum, Pi.smul_apply, smul_eq_mul, mul_assoc,
      mul_comm (spin b)]
  change Real.log (∑ σ, w σ) = _
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_bool, hz, hz,
    show spin true = 1 by rfl, show spin false = -1 by rfl, one_smul, neg_one_smul,
    fieldLogZ_neg, ← two_mul, Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]

variable {J P : E → ℝ} {a b : V → ℝ}

/-- The log partition is increasing in nonnegative couplings and fields. -/
theorem fieldLogZ_mono_nonneg (hJ : 0 ≤ J) (ha : 0 ≤ a) (hJP : J ≤ P) (hab : a ≤ b) :
    fieldLogZ s d J a ≤ fieldLogZ s d P b := by
  have h := fieldLogZ_bonds_zero_mono (ghostFieldGraphSrc s id) (ghostFieldGraphDst d)
    (Sum.const_le_elim_iff.mpr ⟨hJ, ha⟩) (Sum.elim_le_elim_iff.mpr ⟨hJP, hab⟩)
  simpa only [fieldLogZ_ghostFieldGraph, add_le_add_iff_left] using h

/-- Joint supermodularity for arbitrary nonnegative bond and field profiles. -/
theorem fieldLogZ_supermodular (hJ : 0 ≤ J) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fieldLogZ s d J a + fieldLogZ s d P b ≤
      fieldLogZ s d (J ⊓ P) (a ⊓ b) + fieldLogZ s d (J ⊔ P) (a ⊔ b) := by
  have h := fieldLogZ_bonds_zero_supermodular (ghostFieldGraphSrc s id) (ghostFieldGraphDst d)
    (Sum.const_le_elim_iff.mpr ⟨hJ, ha⟩) (Sum.const_le_elim_iff.mpr ⟨hP, hb⟩)
  have hi : Sum.elim J a ⊓ Sum.elim P b = Sum.elim (J ⊓ P) (a ⊓ b) := by
    funext e
    cases e <;> rfl
  have hs : Sum.elim J a ⊔ Sum.elim P b = Sum.elim (J ⊔ P) (a ⊔ b) := by
    funext e
    cases e <;> rfl
  simp only [hi, hs, fieldLogZ_ghostFieldGraph] at h
  linarith only [h]

end TFIMCKG
