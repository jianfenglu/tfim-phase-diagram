module
public import TFIMCKG.OrderedFKIntrinsicBoundary
public import TFIMCKG.OrderedFKRectFaceTranslate

/-! FK positive-association gluing of actual intrinsic path pieces.
The supporting patches may meet or overlap. These results are under
a single normalized FK law, also after freezing the outside bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 650000

variable {E V G X : Type*} [Fintype E]

def orderedFKWeightedEvent (w : (E → Bool) → ℝ) (A : (E → Bool) → Prop) : ℝ :=
  (∑ a, if A a then w a else 0)/(∑ a,w a)

theorem orderedFKWeightedEvent_mono (w : (E → Bool) → ℝ) (hw : ∀ a, 0 ≤ w a)
    {A B : (E → Bool) → Prop} (h : ∀ a, A a → B a) :
    orderedFKWeightedEvent w A ≤ orderedFKWeightedEvent w B := by
  unfold orderedFKWeightedEvent
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun a _ => hw a))
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : A a
  · simp [ha,h _ ha]
  · by_cases hb : B a <;> simp [ha,hb,hw]

theorem orderedFKWeightedEvent_increasing_assoc
    (w : (E → Bool) → ℝ) (hw : ∀ a, 0 ≤ w a) (hZ : 0 < ∑ a,w a)
    (hSM : ∀ a b, w a*w b ≤ w (a⊓b)*w (a⊔b))
    (A B : (E → Bool) → Prop)
    (hA : ∀ ⦃a b⦄, a ≤ b → A a → A b) (hB : ∀ ⦃a b⦄, a ≤ b → B a → B b) :
    orderedFKWeightedEvent w A * orderedFKWeightedEvent w B ≤
      orderedFKWeightedEvent w (fun a => A a ∧ B a) := by
  classical
  let f (a : E → Bool) : ℝ := if A a then 1 else 0
  let q (a : E → Bool) : ℝ := if B a then 1 else 0
  have hf₀ (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  have hq₀ (a) : 0 ≤ q a := by unfold q; split <;> norm_num
  have hf : Monotone f := by
    intro a b h
    by_cases ha : A a
    · simp [f,ha,hA h ha]
    · simpa only [f,ite_eq_right ha] using hf₀ b
  have hg : Monotone q := by
    intro a b h
    by_cases hb : B a
    · simp [q,hb,hB h hb]
    · simpa only [q,ite_eq_right hb] using hq₀ b
  have h := fkg f q w hw hf₀ hq₀ hf hg hSM
  have hI (P : (E → Bool) → Prop) :
      (∑ a,w a*(if P a then (1:ℝ) else 0)) = ∑ a,if P a then w a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : P a <;> simp [ha]
  have hJ : (∑ a,w a*(f a*q a)) = ∑ a,if A a ∧ B a then w a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : A a <;> by_cases hb : B a <;> simp [f,q,ha,hb]
  change (∑ a,w a*(if A a then (1:ℝ) else 0))*(∑ a,w a*(if B a then (1:ℝ) else 0)) ≤
    (∑ a,w a)*(∑ a,w a*(f a*q a)) at h
  rw [hI,hI,hJ] at h
  unfold orderedFKWeightedEvent
  rw [← mul_div_mul_comm,div_le_iff₀ (mul_pos hZ hZ)]
  calc
    _ ≤ (∑ a,w a)*(∑ a,if A a ∧ B a then w a else 0) := h
    _ = _ := by
      field_simp
      apply Finset.sum_congr rfl
      intro a _
      by_cases hh : A a ∧ B a <;> simp [hh]

theorem orderedFKWeightedEvent_all_increasing_ge (w : (E → Bool) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hZ : 0 < ∑ a,w a) (hSM : ∀ a b, w a*w b ≤ w (a⊓b)*w (a⊔b))
    (D : Finset X) (A : X → (E → Bool) → Prop)
    (hA : ∀ i ∈ D, ∀ ⦃a b⦄, a ≤ b → A i a → A i b)
    (p : X → ℝ) (hp : ∀ i ∈ D, 0 ≤ p i)
    (hLower : ∀ i ∈ D, p i ≤ orderedFKWeightedEvent w (A i)) :
    (∏ i ∈ D,p i) ≤ orderedFKWeightedEvent w (fun a => ∀ i ∈ D,A i a) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [orderedFKWeightedEvent,hZ.ne']
  | insert i D hi ih =>
    have hi' : i ∈ insert i D := Finset.mem_insert_self _ _
    have hD' (j) (hj : j ∈ D) : j ∈ insert i D := Finset.mem_insert_of_mem hj
    have hTail := ih (fun j hj => hA j (hD' j hj)) (fun j hj => hp j (hD' j hj))
      (fun j hj => hLower j (hD' j hj))
    have hOne := hLower i hi'
    have hNorm₀ (B : (E → Bool) → Prop) :
        0 ≤ orderedFKWeightedEvent w B := by
      unfold orderedFKWeightedEvent
      exact div_nonneg (Finset.sum_nonneg (fun a _ => by split <;> simp_all)) hZ.le
    rw [Finset.prod_insert hi]
    have hAssoc := orderedFKWeightedEvent_increasing_assoc w hw hZ hSM (A i)
      (fun a => ∀ j ∈ D,A j a) (hA i hi')
      (by intro a b hab ha j hj; exact hA j (hD' j hj) hab (ha j hj))
    have he : (fun a => A i a ∧ ∀ j ∈ D,A j a) = (fun a => ∀ j ∈ insert i D,A j a) :=
      funext (fun a => propext (by simp))
    rw [he] at hAssoc
    exact (mul_le_mul hOne hTail (Finset.prod_nonneg (fun j hj => hp j (hD' j hj)))
      (hNorm₀ (A i))).trans hAssoc

/-- Under the positive-mass actual exterior slice, all prescribed
increasing interior path certificates can be joined, irrespective
of overlap. The factors are normalized slice probabilities. -/
theorem orderedFKExteriorSlice_pathChain_ge [Fintype V] [Fintype G]
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (L : ℕ) (path : ℕ → V)
    (A : ℕ → (E → Bool) → Prop)
    (hA : ∀ i < L, ∀ ⦃v w⦄, v ≤ w → A i v → A i w)
    (hPath : ∀ i < L, ∀ w, A i w → fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) w
      (path i) (path (i+1)))
    (p : ℕ → ℝ) (hp : ∀ i < L, 0 ≤ p i)
    (hRate : ∀ i < L, p i ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) (A i)) :
    (∏ i ∈ Finset.range L,p i) ≤ orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) a (path 0) (path L)) := by
  let w := fun a => fkBoundarySliceWeight s d J (a,b)
  have hw (a) : 0 ≤ w a := fkFreeBondMarginal_nonneg s d J hJ _
  have hSM (v u : E → Bool) : w v*w u ≤ w (v⊓u)*w (v⊔u) := by
    have h0 := fkBoundarySliceWeight_logSupermodular s d J hJ (v,b) (u,b)
    change w v*w u ≤ fkBoundarySliceWeight s d J (v⊓u,b⊓b) *
      fkBoundarySliceWeight s d J (v⊔u,b⊔b) at h0
    simpa only [inf_idem,sup_idem] using h0
  have hProd := orderedFKWeightedEvent_all_increasing_ge w hw hb hSM (Finset.range L) A
    (fun i hi => hA i (Finset.mem_range.mp hi)) p
    (fun i hi => hp i (Finset.mem_range.mp hi)) (fun i hi => hRate i (Finset.mem_range.mp hi))
  apply hProd.trans
  apply orderedFKWeightedEvent_mono w hw
  intro a ha
  have hc (j : ℕ) (hj : j ≤ L) :
      fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) a (path 0) (path j) := by
    induction j with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      have hJ' : j < L := by omega
      exact Relation.EqvGen.trans _ _ _ (ih hJ'.le) (hPath j hJ' _ (ha j (Finset.mem_range.mpr hJ')))
  exact hc L le_rfl

end TFIMCKG
