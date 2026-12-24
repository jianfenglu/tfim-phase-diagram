module
public import TFIMCKG.OrderedFKConditionalBatch

/-! Product trial bounds under arbitrary revealed exterior information.
Disjointness is only used to guarantee that earlier events never
inspect new bonds; no independence assumption enters the proof. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E I : Type*} [Fintype V] [Fintype E]

def orderedFKEventSupport (S : Finset E) (P : (E → Bool) → Prop) : Prop :=
  ∀ e ∉ S, orderedFKDoesNotRead P e

def orderedFKUniformTrial (s d : E → V) (J : E → ℝ)
    (S : Finset E) (P : (E → Bool) → Prop) (p : ℝ) : Prop :=
  ∀ A : (E → Bool) → Prop, (∀ e ∈ S, orderedFKDoesNotRead A e) →
    p * orderedFKEventMass s d J A ≤ orderedFKEventMass s d J (fun w => A w ∧ P w)

omit [Fintype V] [Fintype E] in
theorem orderedFKEventSupport_allValue (S : Finset E) (b : Bool) :
    orderedFKEventSupport S (orderedFKAllValue S b) :=
  fun e he => orderedFKDoesNotRead_allValue S b e he

omit [Fintype V] [Fintype E] in
theorem orderedFKEventSupport_someOpen (S : Finset E) :
    orderedFKEventSupport S (orderedFKSomeOpen S) :=
  fun e he => orderedFKDoesNotRead_someOpen S e he

theorem orderedFKUniformTrial_allOpen (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset E) : orderedFKUniformTrial s d J S (orderedFKAllValue S true)
      (∏ e ∈ S, orderedFKOpenLower (J e)) :=
  fun A hA => orderedFKEventMass_allOpen_ge s d J hJ A S hA

theorem orderedFKUniformTrial_someOpen (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset E) : orderedFKUniformTrial s d J S (orderedFKSomeOpen S)
      (1 - Real.exp (-∑ e ∈ S,J e)) :=
  fun A hA => orderedFKEventMass_someOpen_ge s d J hJ A S hA

theorem orderedFKUniformTrial_allClosed (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset E) : orderedFKUniformTrial s d J S (orderedFKAllValue S false)
      (Real.exp (-2*∑ e ∈ S,J e)) :=
  fun A hA => (orderedFKEventMass_allClosed_bounds s d J hJ A S hA).1

omit [Fintype E] in
private theorem orderedFKDoesNotRead_allTests (B : I → (E → Bool) → Prop)
    (D : Finset I) (e : E) (hB : ∀ i ∈ D, orderedFKDoesNotRead (B i) e) :
    orderedFKDoesNotRead (fun w => ∀ i ∈ D, B i w) e := by
  intro a b
  exact ⟨fun h i hi => (hB i hi a b).1 (h i hi), fun h i hi => (hB i hi a b).2 (h i hi)⟩

/-- All required local successes in disjoint patches can be paid by
multiplying their uniform conditional rates. -/
theorem orderedFKDisjointTrials_all_ge (s d : E → V) (J : E → ℝ)
    (A : (E → Bool) → Prop) (I₀ : Finset I) (S : I → Finset E)
    (B : I → (E → Bool) → Prop) (p : I → ℝ)
    (hA : ∀ i ∈ I₀, ∀ e ∈ S i, orderedFKDoesNotRead A e)
    (hD : ∀ i ∈ I₀, ∀ j ∈ I₀, i ≠ j → Disjoint (S i) (S j))
    (hS : ∀ i ∈ I₀, orderedFKEventSupport (S i) (B i))
    (hp : ∀ i ∈ I₀, 0 ≤ p i)
    (hTrial : ∀ i ∈ I₀, orderedFKUniformTrial s d J (S i) (B i) (p i)) :
    (∏ i ∈ I₀, p i)*orderedFKEventMass s d J A ≤
      orderedFKEventMass s d J (fun w => A w ∧ ∀ i ∈ I₀, B i w) := by
  induction I₀ using Finset.induction_on with
  | empty =>
    rw [orderedFKEventMass_congr s d J (fun w => A w ∧ ∀ i ∈ (∅ : Finset I), B i w) A (by simp),
      Finset.prod_empty,one_mul]
  | insert i D hi ih =>
    let D' := fun w => A w ∧ ∀ j ∈ D, B j w
    have hiD := Finset.mem_insert_self i D
    have hRead (e : E) (he : e ∈ S i) : orderedFKDoesNotRead D' e :=
      orderedFKDoesNotRead_and e (hA i hiD e he) (orderedFKDoesNotRead_allTests B D e fun j hj =>
        hS j (Finset.mem_insert_of_mem hj) e fun he' =>
          (Finset.disjoint_left.mp (hD i hiD j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)))) he he')
    have hI := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun a ha b hb => hD a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun j hj => hS j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hTrial j (Finset.mem_insert_of_mem hj))
    have hStep := hTrial i hiD D' hRead
    rw [Finset.prod_insert hi,mul_assoc,
      orderedFKEventMass_congr s d J (fun w => A w ∧ ∀ j ∈ insert i D, B j w)
        (fun w => D' w ∧ B i w) (by intro w; simp [D',and_left_comm,and_comm])]
    exact (mul_le_mul_of_nonneg_left hI (hp i hiD)).trans hStep

/-- The probability that all fresh local trials fail has the product
upper bound, even when the joint FK law is strongly correlated. -/
theorem orderedFKDisjointTrials_none_le (s d : E → V) (J : E → ℝ)
    (A : (E → Bool) → Prop) (I₀ : Finset I) (S : I → Finset E)
    (B : I → (E → Bool) → Prop) (p : I → ℝ)
    (hA : ∀ i ∈ I₀, ∀ e ∈ S i, orderedFKDoesNotRead A e)
    (hD : ∀ i ∈ I₀, ∀ j ∈ I₀, i ≠ j → Disjoint (S i) (S j))
    (hS : ∀ i ∈ I₀, orderedFKEventSupport (S i) (B i))
    (hp : ∀ i ∈ I₀, p i ≤ 1)
    (hTrial : ∀ i ∈ I₀, orderedFKUniformTrial s d J (S i) (B i) (p i)) :
    orderedFKEventMass s d J (fun w => A w ∧ ∀ i ∈ I₀, ¬B i w) ≤
      (∏ i ∈ I₀, (1-p i))*orderedFKEventMass s d J A := by
  induction I₀ using Finset.induction_on with
  | empty =>
    rw [orderedFKEventMass_congr s d J (fun w => A w ∧ ∀ i ∈ (∅ : Finset I), ¬B i w) A (by simp),
      Finset.prod_empty,one_mul]
  | insert i D hi ih =>
    let D' := fun w => A w ∧ ∀ j ∈ D, ¬B j w
    have hiD := Finset.mem_insert_self i D
    have hRead (e : E) (he : e ∈ S i) : orderedFKDoesNotRead D' e :=
      orderedFKDoesNotRead_and e (hA i hiD e he) (orderedFKDoesNotRead_allTests _ D e fun j hj =>
        orderedFKDoesNotRead_not e (hS j (Finset.mem_insert_of_mem hj) e fun he' =>
          (Finset.disjoint_left.mp (hD i hiD j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)))) he he'))
    have hI := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun a ha b hb => hD a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun j hj => hS j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hTrial j (Finset.mem_insert_of_mem hj))
    have hStep : orderedFKEventMass s d J (fun w => D' w ∧ ¬B i w) ≤
        (1-p i)*orderedFKEventMass s d J D' := by
      have hT := hTrial i hiD D' hRead
      linarith only [orderedFKEventMass_split s d J D' (B i), hT]
    rw [Finset.prod_insert hi,mul_assoc,
      orderedFKEventMass_congr s d J (fun w => A w ∧ ∀ j ∈ insert i D, ¬B j w)
        (fun w => D' w ∧ ¬B i w) (by intro w; simp [D',and_left_comm,and_comm])]
    exact hStep.trans (mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr (hp i hiD)))

end TFIMCKG
