module
public import TFIMCKG.OrderedFiniteContourCost
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Law of total probability for the manuscript's separated
closed-bond bound. Geometry is averaged only after multiplying
the independent internal-cluster error estimates on each fiber. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {Γ E : Type*} [Fintype Γ]

theorem orderedGeom_bad_indicator_product (T : Finset E) (Bad : E→Γ→Prop) (g : Γ) :
    (∏ e∈T,if Bad e g then (1:ℝ) else 0)=(if ∀ e∈T,Bad e g then 1 else 0) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    rw [Finset.prod_insert he,ih]
    simp only [Finset.forall_mem_insert]
    by_cases h : Bad e g <;> by_cases h' : ∀ f∈T,Bad f g <;> simp [h,h']

theorem orderedGeom_separated_product_bound
    (w : Γ→ℝ) (Bad : E→Γ→Prop) (T : Finset E) (q η : ℝ) (hη : 0≤η)
    (hGeom : ∀ S⊆T,orderedMeasuredEventMass w (fun g=>∀ e∈S,Bad e g)≤q^S.card) :
    (∑ g,w g*(∏ e∈T,(η+if Bad e g then 1 else 0)))≤(q+η)^T.card := by
  classical
  have hExp (g : Γ) :
      (∏ e∈T,(η+if Bad e g then (1:ℝ) else 0))=
      ∑ S∈T.powerset,(if ∀ e∈S,Bad e g then 1 else 0)*(∏ _e∈T\S,η) := by
    simp_rw [add_comm η]
    rw [Finset.prod_add]
    exact Finset.sum_congr rfl (fun S _=>congrArg (·*(∏ _e∈T\S,η))
      (orderedGeom_bad_indicator_product S Bad g))
  calc
    _ = ∑ S∈T.powerset,orderedMeasuredEventMass w (fun g=>∀ e∈S,Bad e g)*
          (∏ _e∈T\S,η) := by
      simp_rw [hExp,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      unfold orderedMeasuredEventMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : ∀ e∈S,Bad e g <;> simp [h]
    _ ≤ ∑ S∈T.powerset,q^S.card*(∏ _e∈T\S,η) := by
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_right (hGeom S (Finset.mem_powerset.mp hS)) (by positivity)
    _ = _ := by
      simp_rw [←Finset.prod_const]
      rw [←Finset.prod_add,Finset.prod_const]

/-- Quantifies over the actual conditional color probability of all
closed edges, not a product of their marginal closed probabilities.
The latter need not be independent when large clusters can merge. -/
theorem orderedGeomColor_separated_closed_cost
    (w : Γ→ℝ) (hw : ∀ g,0≤w g) (Pclosed : Γ→ℝ)
    (Bad : E→Γ→Prop) (T : Finset E) (q η : ℝ) (hη : 0≤η)
    (hColor : ∀ g,Pclosed g≤∏ e∈T,(η+if Bad e g then 1 else 0))
    (hGeom : ∀ S⊆T,orderedMeasuredEventMass w (fun g=>∀ e∈S,Bad e g)≤q^S.card) :
    (∑ g,w g*Pclosed g)≤(q+η)^T.card := by
  apply le_trans _ (orderedGeom_separated_product_bound w Bad T q η hη hGeom)
  exact Finset.sum_le_sum (fun g _=>mul_le_mul_of_nonneg_left (hColor g) (hw g))

end TFIMCKG
