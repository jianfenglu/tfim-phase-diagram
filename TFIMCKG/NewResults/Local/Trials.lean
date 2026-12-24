module

public import TFIMCKG.NewResults.Currents.Energy

/-!
# Trials with a parity test followed by a reserve test

Appendix J.9.4, L5402–5411. A trial can have a different favorable
parity for each fixed exterior. Its second step needs a lower bound
only on favorable configurations. No independence between distinct
trials is needed.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → ℝ} {ν : Y → ℝ} {p q : ℝ}

/-- An event that can use at most one bit on each fiber. -/
theorem orderedMeasuredEventMass_fiber_bound {I K : Type} [Fintype I]
    (hμ : ∀ x, 0 ≤ μ x) (hp : 0 ≤ p) (F : X → I) (bit : X → K)
    (hb : ∀ i b,
      orderedMeasuredEventMass μ (fun x => F x = i ∧ bit x = b) ≤
        p * orderedMeasuredEventMass μ (fun x => F x = i))
    {A B : X → Prop} (hA : ∀ x y, F x = F y → A x → A y)
    (hB : ∀ x y, F x = F y → μ x ≠ 0 → μ y ≠ 0 → B x → B y → bit x = bit y) :
    orderedMeasuredEventMass μ (fun x => A x ∧ B x) ≤ p * orderedMeasuredEventMass μ A := by
  have split (C : X → Prop) : orderedMeasuredEventMass μ C =
      ∑ i, orderedMeasuredEventMass μ (fun x => F x = i ∧ C x) := by
    simp only [orderedMeasuredEventMass]
    rw [Finset.sum_comm (f := fun (i : I) (x : X) => _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : C x <;> simp [h]
  rw [split,split A, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ∃ y, F y = i ∧ A y ∧ B y ∧ μ y ≠ 0
  · obtain ⟨y,rfl,ha,hb',hpos⟩ := h
    have he : (fun x => F x = F y ∧ A x) = (fun x => F x = F y) := by
      funext x
      exact propext ⟨And.left,fun hx => ⟨hx,hA y x hx.symm ha⟩⟩
    rw [he]
    refine le_trans ?_ (hb _ (bit y))
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : μ x = 0
    · simp [hx]
    by_cases hc : F x = F y ∧ A x ∧ B x
    · simp [hc.1,hc.2.1,hc.2.2,hB x y hc.1 hx hpos hc.2.2 hb']
    · rw [ite_eq_right hc]
      split
      · exact hμ _
      · exact le_rfl
  · refine le_trans (le_of_eq ?_) (mul_nonneg hp (orderedMeasuredEventMass_nonneg _ hμ _))
    refine Finset.sum_eq_zero fun x _ => ?_
    split
    · rename_i hx
      exact by_contra fun hn => h ⟨x,hx.1,hx.2.1,hx.2.2,hn⟩
    · rfl

/-- A two-stage trial in the product of two finite laws. -/
theorem orderedMeasuredEventMass_trial
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hq : 0 ≤ q)
    {A B : X → Y → Prop} {G : X → Prop}
    (h₁ : ∀ y, p * orderedMeasuredEventMass μ (fun x => A x y) ≤
      orderedMeasuredEventMass μ (fun x => A x y ∧ G x))
    (h₂ : ∀ x, μ x ≠ 0 → G x → q * orderedMeasuredEventMass ν (A x) ≤
      orderedMeasuredEventMass ν (fun y => A x y ∧ B x y)) :
    orderedMeasuredEventMass (fun t : X × Y => μ t.1 * ν t.2)
        (fun t => A t.1 t.2 ∧ ¬B t.1 t.2) ≤
      (1-p*q) * orderedMeasuredEventMass (fun t : X × Y => μ t.1 * ν t.2)
        (fun t => A t.1 t.2) := by
  let w (t : X × Y) := μ t.1 * ν t.2
  have row (Z : X → Y → Prop) : orderedMeasuredEventMass w (fun t => Z t.1 t.2) =
      ∑ x, μ x * orderedMeasuredEventMass ν (Z x) := by
    simp only [orderedMeasuredEventMass,Fintype.sum_prod_type,w,Finset.mul_sum,mul_ite,mul_zero]
  have col (Z : X → Y → Prop) : orderedMeasuredEventMass w (fun t => Z t.1 t.2) =
      ∑ y, orderedMeasuredEventMass μ (fun x => Z x y) * ν y := by
    simp only [orderedMeasuredEventMass,Fintype.sum_prod_type,w,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
  have first : p * orderedMeasuredEventMass w (fun t => A t.1 t.2) ≤
      orderedMeasuredEventMass w (fun t => A t.1 t.2 ∧ G t.1) := by
    rw [col A,col (fun x y => A x y ∧ G x),Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁ y) (hν y)
  have second : q * orderedMeasuredEventMass w (fun t => A t.1 t.2 ∧ G t.1) ≤
      orderedMeasuredEventMass w (fun t => A t.1 t.2 ∧ B t.1 t.2) := by
    rw [row (fun x y => A x y ∧ G x),row (fun x y => A x y ∧ B x y),Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : μ x = 0
    · simp [hx]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hμ x)
    by_cases hg : G x
    · simpa only [hg,and_true] using h₂ x hx hg
    · simpa [hg,orderedMeasuredEventMass] using
        orderedMeasuredEventMass_nonneg _ hν (fun y => A x y ∧ B x y)
  have hs := orderedMeasuredEventMass_split w (fun t => A t.1 t.2) (fun t => B t.1 t.2)
  change orderedMeasuredEventMass w _ ≤ _ * orderedMeasuredEventMass w _
  linarith only [hs,(mul_le_mul_of_nonneg_left first hq).trans second]

/-- Iterating a conditional failure bound over a finite collection. -/
theorem orderedMeasuredEventMass_iterate {I : Type}
    (hμ : ∀ x, 0 ≤ μ x) (hp : 0 ≤ p) (S : Finset I)
    (B : I → X → Prop)
    (h : ∀ i ∈ S, ∀ T : Finset I, T ⊆ S → i ∉ T →
      orderedMeasuredEventMass μ (fun x => (∀ j ∈ T, B j x) ∧ B i x) ≤
        p * orderedMeasuredEventMass μ (fun x => ∀ j ∈ T, B j x)) :
    orderedMeasuredEventMass μ (fun x => ∀ i ∈ S, B i x) ≤ p ^ S.card * ∑ x, μ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [orderedMeasuredEventMass]
  | insert i S hi ih =>
    have hsub := Finset.subset_insert i S
    have hh := h i (Finset.mem_insert_self _ _) S hsub hi
    have ht := ih fun j hj T hT => h j (hsub hj) T (hT.trans hsub)
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine le_trans (orderedMeasuredEventMass_mono _ hμ ?_)
      (hh.trans (mul_le_mul_of_nonneg_left ht hp))
    exact fun x hx => ⟨fun j hj => hx j (hsub hj),hx i (Finset.mem_insert_self _ _)⟩

end TFIMCKG
