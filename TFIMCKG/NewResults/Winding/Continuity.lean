module

public import TFIMCKG.NewResults.Transfer.Seam
public import TFIMCKG.NewResults.Walls.Compare

/-!
# Spatial coupling dependence, uniform in the time discretization

In a fixed square we can approach the critical coupling from below
before choosing the mesh. Each spatial bond costs at most the change
in coupling, even on a signed seam.
-/

public section
namespace TFIMCKG

theorem fieldLogZ_bonds_sub_le {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) (J P : E → ℝ) :
    fieldLogZ s d J 0 - fieldLogZ s d P 0 ≤ ∑ e, |J e - P e| := by
  let F (U : E → ℝ) (x : SpinConfig V) := ∑ e, U e * spin (x (s e)) * spin (x (d e))
  have he (U : E → ℝ) :
      logMeanExp (F U) = fieldLogZ s d U 0 - Real.log (Fintype.card (SpinConfig V) : ℝ) := by
    simp only [logMeanExp,fieldLogZ,disorderedIsingWeight,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero,Real.exp_zero,mul_one,fkSpinWeight,← Real.exp_sum,F]
  rw [← sub_sub_sub_cancel_right _ _ (Real.log (Fintype.card (SpinConfig V) : ℝ)),
    ← he, ← he]
  apply logMeanExp_sub_le
  intro x
  unfold F
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul,← sub_mul]
  refine (le_abs_self _).trans_eq ?_
  have hs (u : Bool) : |spin u| = 1 := by cases u <;> simp [spin]
  rw [abs_mul,abs_mul,hs,hs,mul_one,mul_one]

theorem cylinderLogZ_sub_le (K k g : ℝ) (M L : ℕ) (r : ℝ) (hr : |r| = 1) :
    cylinderLogZ K g K (r*K) M L L - cylinderLogZ k g k (r*k) M L L ≤
      2 * L^2 * |K-k| := by
  refine (fieldLogZ_bonds_sub_le _ _ _ _).trans_eq ?_
  have he (e : CylinderEdge L L) : |cylinderCoupling K K (r*K) e -
      cylinderCoupling k k (r*k) e| = |K-k| := by
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · simp [cylinderCoupling,axialCoupling]
    · simp only [cylinderCoupling,axialCoupling]
      split
      · rw [← mul_sub,abs_mul,hr,one_mul]
      · rfl
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [graphFKCoupling,sub_self,abs_zero,Finset.sum_const_zero,add_zero,
    ← sub_div,abs_div,he,Nat.abs_cast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (↑(M+1:ℕ):ℝ) ≠ 0),CylinderEdge,
    CylinderVertex,Fintype.card_sum,Fintype.card_prod]
  push_cast
  ring

theorem seamLoss_sub_le (K k g : ℝ) (M L : ℕ) :
    seamLoss K g K M L L - seamLoss k g k M L L ≤ 4 * L^2 * |K-k| := by
  have h₁ := cylinderLogZ_sub_le K k g M L 1 abs_one
  have h₂ := cylinderLogZ_sub_le k K g M L (-1) (by simp)
  simp only [one_mul] at h₁
  simp only [neg_one_mul,abs_sub_comm k K] at h₂
  unfold seamLoss
  linarith only [h₁,h₂]

end TFIMCKG
