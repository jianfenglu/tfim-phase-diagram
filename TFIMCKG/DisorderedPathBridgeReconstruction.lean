module
public import TFIMCKG.DisorderedPathBridgeCircularReference
/-! The cost from opposing bridge endpoints is averaged against the exact
tilted whole path, not charged on every grid interval. Product bridge
reconstruction uses the ordinary telescoping variation estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedBridgeTilt_mean_le {Ω : Type*} [Fintype Ω] (q h F : Ω→ℝ)
    (a : ℝ) (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x,|h x|≤a) (hF : ∀ x,0≤F x) :
    (∑ x,disorderedBridgeTilt q h x*F x) ≤ Real.exp (2*a) * ∑ x,q x*F x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (disorderedBridgeTilt_bounds q h a hq hq1 hh x).2 (hF x)

theorem disorderedCircleTilt_flip_mean (M : ℕ) (δ : ℝ) (hδ : 0≤δ)
    (h : (Fin (M+1)→Bool)→ℝ) (a : ℝ) (hh : ∀ w,|h w|≤a) :
    (∑ w,disorderedBridgeTilt (disorderedCircleReference M δ) h w * disorderedCircleFlipNumber w) ≤
      Real.exp (2*a)*((((M:ℝ)+1)*δ)*Real.tanh (((M:ℝ)+1)*δ)) := by
  have hq (w : Fin (M+1)→Bool) : 0≤disorderedCircleReference M δ w :=
    div_nonneg (disorderedCircleWeight_nonneg M δ hδ w) (by positivity)
  apply (disorderedBridgeTilt_mean_le (disorderedCircleReference M δ) h disorderedCircleFlipNumber a
    hq (disorderedCircleReference_sum M δ) hh ?_).trans
  · exact mul_le_mul_of_nonneg_left (disorderedCircleReference_flip_mean M δ hδ) (Real.exp_pos _).le
  · intro w
    unfold disorderedCircleFlipNumber
    exact Finset.sum_nonneg (fun i _=>by split <;> norm_num)

theorem disorderedBridge_tensor_variation {A B : Type*} [Fintype A] [Fintype B]
    (p q : A→ℝ) (r s : B→ℝ)
    (hq : ∀ x,0≤q x) (hqs : ∑ x,q x=1)
    (hr : ∀ y,0≤r y) (hrs : ∑ y,r y=1) :
    ∑ x : A×B, |p x.1*r x.2-q x.1*s x.2| ≤
      (∑ x,|p x-q x|)+(∑ y,|r y-s y|) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : A, ∑ y : B, (|p x-q x| *r y+q x*|r y-s y|) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      calc
        _ = |(p x-q x)*r y+q x*(r y-s y)| := by congr 1; ring
        _ ≤ _ := by
          simpa only [abs_mul,abs_of_nonneg (hq x),abs_of_nonneg (hr y)] using
            (abs_add_le ((p x-q x)*r y) (q x*(r y-s y)))
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,hrs,mul_one,←Finset.sum_mul,hqs,one_mul]

end TFIMCKG
