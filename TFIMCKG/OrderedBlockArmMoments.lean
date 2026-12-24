module
public import TFIMCKG.OrderedBoundarySandwich
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Short-arm concentration within a comparison-box color. The
Bernoulli Laplace bound uses all finite separated failure subfamilies;
it does not assume independence. The long-arm deficit is paid by
the first moment of the actual dyadic arm loss. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {Ω X : Type*} [Fintype Ω]

def orderedArmFailureIndicator (P : Prop) : ℝ := if P then 1 else 0

private theorem orderedArmFailure_prod (F : X → Ω → Prop) (T : Finset X) (ω : Ω) :
    (∏ x∈T,orderedArmFailureIndicator (F x ω)) =
      orderedArmFailureIndicator (∀ x∈T,F x ω) := by
  by_cases h : ∀ x∈T,F x ω
  · rw [orderedArmFailureIndicator,if_pos h]
    exact Finset.prod_eq_one (fun x hx => by simp [orderedArmFailureIndicator,h x hx])
  · push_neg at h
    obtain ⟨x,hx,hf⟩ := h
    rw [orderedArmFailureIndicator,if_neg (fun h => hf (h x hx))]
    exact Finset.prod_eq_zero hx (by simp [orderedArmFailureIndicator,hf])

theorem orderedArmColor_laplace
    (w : Ω → ℝ) (hw : ∀ ω,0≤w ω) (F : X → Ω → Prop) (S : Finset X)
    (a q : ℝ) (ha : 0≤a) (ha₁ : a≤1) (hq : 0≤q)
    (hAll : ∀ T⊆S,
      (∑ ω,w ω*orderedArmFailureIndicator (∀ x∈T,F x ω))≤q^T.card) :
    (∑ ω,w ω*(∏ x∈S,((1-a)*orderedArmFailureIndicator (F x ω)+a))) ≤
      ((1-a)*q+a)^S.card := by
  let c (T : Finset X) := (1-a)^T.card*a^(S\T).card
  have hc (T : Finset X) : 0≤c T := by
    unfold c
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ha₁) _) (pow_nonneg ha _)
  have hExp (ω : Ω) :
      (∏ x∈S,((1-a)*orderedArmFailureIndicator (F x ω)+a)) =
        ∑ T∈S.powerset,c T*orderedArmFailureIndicator (∀ x∈T,F x ω) := by
    rw [Finset.prod_add (fun x => (1-a)*orderedArmFailureIndicator (F x ω)) (fun _ => a) S]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, orderedArmFailure_prod]
    unfold c
    ring
  have hNum :
      (∑ ω,w ω*(∏ x∈S,((1-a)*orderedArmFailureIndicator (F x ω)+a))) =
      ∑ T∈S.powerset,c T*(∑ ω,w ω*orderedArmFailureIndicator (∀ x∈T,F x ω)) := by
    simp_rw [hExp,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [hNum]
  calc
    _ ≤ ∑ T∈S.powerset,c T*q^T.card := Finset.sum_le_sum (fun T hT =>
      mul_le_mul_of_nonneg_left (hAll T (Finset.mem_powerset.mp hT)) (hc T))
    _ = ((1-a)*q+a)^S.card := by
      rw [← Finset.prod_const,Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      simp only [c,Finset.prod_const,mul_pow]
      ring

theorem orderedArm_longDeficit_markov (w : Ω → ℝ) (hw : ∀ a,0≤w a)
    (A B : X → Ω → Prop) (S : Finset X) (τ δ : ℝ) (hτ : 0<τ) (hδ : 0≤δ)
    (hLoss : ∀ x∈S, (∑ ω,w ω*orderedArmFailureIndicator (A x ω ∧ ¬B x ω))≤δ) :
    (∑ ω,w ω*orderedArmFailureIndicator
      (τ < ∑ x∈S,orderedArmFailureIndicator (A x ω ∧ ¬B x ω))) ≤ (S.card:ℝ)*δ/τ := by
  apply (le_div_iff₀ hτ).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ ω,w ω*(∑ x∈S,orderedArmFailureIndicator (A x ω ∧ ¬B x ω)) := by
      apply Finset.sum_le_sum
      intro ω _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw ω)
      unfold orderedArmFailureIndicator
      split_ifs with h
      · simpa only [one_mul] using h.le
      · have hNon : 0≤∑ x∈S, if A x ω ∧ ¬B x ω then (1:ℝ) else 0 :=
          Finset.sum_nonneg (fun x _ => by split <;> norm_num)
        rw [zero_mul]
        exact Finset.sum_nonneg (fun x _ => by split <;> norm_num)
    _ ≤ (S.card:ℝ)*δ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum hLoss).trans_eq (by simp [nsmul_eq_mul])

end TFIMCKG
