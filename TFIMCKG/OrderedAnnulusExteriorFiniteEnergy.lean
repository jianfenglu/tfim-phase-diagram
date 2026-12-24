module
public import TFIMCKG.OrderedAnnulusEmbeddedRate
public import TFIMCKG.OrderedFKConditionalBatch

/-! Finite energy for fresh actual bridges under an arbitrary fixed
exterior slice. The exact slice normalizer is proved by splitting the
original finite FK partition sum. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

def orderedFKMatchesOutside (b : G → Bool) (a : E ⊕ G → Bool) : Prop :=
  (fun e => a (.inr e)) = b

private theorem orderedFKMatchesOutside_unread (b : G → Bool) (e : E) :
    orderedFKDoesNotRead (orderedFKMatchesOutside b) (.inl e) := by
  intro a c
  have he : ∀ j : G, @Function.update _ _ (fun a b => Classical.propDecidable (a=b)) a (.inl e) c
      (.inr j) = a (.inr j) := fun j =>
    @Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a=b)) _ _ Sum.inr_ne_inl c a
  unfold orderedFKMatchesOutside
  rw [show (fun j : G => @Function.update _ _ (fun a b => Classical.propDecidable (a=b)) a (.inl e) c
      (.inr j)) = (fun j : G => a (.inr j)) from funext he]

/-- Restricting to one exterior configuration in the full graph
gives exactly the same unnormalized interior weighted mass as the
literal slice. -/
theorem orderedFKExteriorEvent_eq_mass (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (b : G → Bool) (A : (E → Bool) → Prop) :
    orderedFKEventMass s d J (fun w => orderedFKMatchesOutside b w ∧ A (fun e => w (.inl e))) =
      ∑ a : E → Bool, if A a then fkBoundarySliceWeight s d J (a,b) else 0 := by
  letI : DecidableEq (E ⊕ G) := fun a b => Classical.propDecidable (a = b)
  let e := Equiv.sumArrowEquivProdArrow E G Bool
  unfold orderedFKEventMass
  calc
    _ = ∑ z : (E → Bool) × (G → Bool),
        if z.2 = b ∧ A z.1 then fkBoundarySliceWeight s d J z else 0 := by
      apply Fintype.sum_equiv e
      intro w
      have he : Sum.elim (fun a => w (.inl a)) (fun a => w (.inr a)) = w := by
        funext a; rcases a with a|a <;> rfl
      have h₂ : (e w).2 = (fun a => w (.inr a)) := rfl
      have h₁ : (e w).1 = (fun a => w (.inl a)) := rfl
      rw [h₂,h₁]
      by_cases h : (fun a : G => w (.inr a)) = b ∧ A (fun a => w (.inl a))
      · simp only [orderedFKMatchesOutside,h,if_true]
        simp only [fkBoundarySliceWeight,h₁,h₂,he]
      · simp only [orderedFKMatchesOutside,h,if_false]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hn
        simp [hn]
      · simp

omit [Fintype V] in
private def orderedFKInteriorEdges (S : Finset E) : Finset (E ⊕ G) :=
  S.map ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

/-- A bridge somewhere in a selected physical time window under any
positive-mass frozen exterior. The exponent charges the sum of the
actual cell couplings in that window. -/
theorem orderedFKExteriorSlice_someOpen_ge (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (S : Finset E) :
    1-Real.exp (-∑ e ∈ S,J (.inl e)) ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) (orderedFKSomeOpen S) := by
  let S' : Finset (E ⊕ G) := orderedFKInteriorEdges S
  let P := orderedFKMatchesOutside (E:=E) b
  have hP (f) (hf : f ∈ S') : orderedFKDoesNotRead P f := by
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hf
    exact orderedFKMatchesOutside_unread b e
  have h := orderedFKEventMass_someOpen_ge s d J hJ P S' hP
  have hJ' : (∑ e ∈ S',J e) = ∑ e ∈ S,J (.inl e) := Finset.sum_map _ _ _
  rw [hJ'] at h
  have hZ : orderedFKEventMass s d J P = finiteSlicePartition (fkBoundarySliceWeight s d J) b := by
    have he := orderedFKExteriorEvent_eq_mass s d J b (fun _ => True)
    have he' : (fun w => orderedFKMatchesOutside b w ∧ True) = P :=
      funext (fun w => propext ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩)
    rw [he'] at he
    simpa only [ite_true,finiteSlicePartition] using he
  have hObs : (fun w => P w ∧ orderedFKSomeOpen S' w) =
      (fun w => orderedFKMatchesOutside b w ∧ orderedFKSomeOpen S (fun e => w (.inl e))) := by
    funext w
    apply propext
    refine Iff.rfl.and ?_
    constructor
    · rintro ⟨f,hf,ho⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
      exact ⟨e,he,ho⟩
    · rintro ⟨e,he,ho⟩
      exact ⟨.inl e,Finset.mem_map.mpr ⟨e,he,rfl⟩,ho⟩
  rw [hZ,hObs,orderedFKExteriorEvent_eq_mass] at h
  exact (le_div_iff₀ hb).mpr h

/-- Conditional lower bound for all designated interior bonds open.
In particular, the product temporal rates can clear new inward
columns even under arbitrary exterior wiring. -/
theorem orderedFKExteriorSlice_allOpen_ge (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (S : Finset E) :
    (∏ e ∈ S, orderedFKOpenLower (J (.inl e))) ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) (orderedFKAllValue S true) := by
  let S' : Finset (E ⊕ G) := orderedFKInteriorEdges S
  let P := orderedFKMatchesOutside (E:=E) b
  have hP (f) (hf : f ∈ S') : orderedFKDoesNotRead P f := by
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hf
    exact orderedFKMatchesOutside_unread b e
  have h := orderedFKEventMass_allOpen_ge s d J hJ P S' hP
  have hJ' : (∏ e ∈ S', orderedFKOpenLower (J e)) =
      ∏ e ∈ S, orderedFKOpenLower (J (.inl e)) := Finset.prod_map _ _ _
  rw [hJ'] at h
  have hZ : orderedFKEventMass s d J P = finiteSlicePartition (fkBoundarySliceWeight s d J) b := by
    have he := orderedFKExteriorEvent_eq_mass s d J b (fun _ => True)
    have he' : (fun w => orderedFKMatchesOutside b w ∧ True) = P :=
      funext (fun w => propext ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩)
    rw [he'] at he
    simpa only [ite_true,finiteSlicePartition] using he
  have hObs : (fun w => P w ∧ orderedFKAllValue S' true w) =
      (fun w => orderedFKMatchesOutside b w ∧ orderedFKAllValue S true (fun e => w (.inl e))) := by
    funext w
    apply propext
    refine Iff.rfl.and ?_
    constructor
    · intro h e he
      exact h (.inl e) (Finset.mem_map.mpr ⟨e,he,rfl⟩)
    · intro h f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
      exact h e he
  rw [hZ,hObs,orderedFKExteriorEvent_eq_mass] at h
  exact (le_div_iff₀ hb).mpr h

end TFIMCKG
