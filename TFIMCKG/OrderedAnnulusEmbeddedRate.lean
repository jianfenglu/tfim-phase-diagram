module
public import TFIMCKG.OrderedAnnulusFKChain

/-! Lower bounds on every physical subpatch increasing event under
an arbitrary positive-mass exterior slice. The proof uses exact
normalized graph embedding and the closed-boundary comparator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V F W G : Type*} [Fintype E] [Fintype V]

theorem orderedFKWeightedEvent_complement (w : (E → Bool) → ℝ)
    (hZ : (∑ a,w a) ≠ 0) (A : (E → Bool) → Prop) :
    orderedFKWeightedEvent w (fun a => ¬A a) = 1-orderedFKWeightedEvent w A := by
  unfold orderedFKWeightedEvent
  have h : (∑ a,@ite ℝ (¬A a) (Classical.propDecidable _) (w a) 0) = (∑ a,w a) - (∑ a,if A a then w a else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : A a <;> simp [ha]
  rw [h,sub_div,div_self hZ]

theorem orderedFKWeightedEvent_eq_average (s d : E → V) (J : E → ℝ)
    (A : (E → Bool) → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) A =
      fkFreeAverage s d J (fun a => if A a then 1 else 0) := by
  unfold orderedFKWeightedEvent fkFreeAverage fkFreePartition
  apply congrArg₂ (· / ·) _ rfl
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : A a <;> simp [ha]

theorem orderedFKWeightedEvent_eq_slice [Fintype G] (s d : E ⊕ G → V)
    (J : E ⊕ G → ℝ) (b : G → Bool) (A : (E → Bool) → Prop) :
    orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) A =
      finiteSliceMean (fkBoundarySliceWeight s d J) (fun w => if A w.1 then 1 else 0) b := by
  unfold orderedFKWeightedEvent finiteSliceMean finiteSlicePartition
  apply congrArg₂ (· / ·) _ rfl
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : A a <;> simp [ha]

/-- Transfer a free-subpatch rate to the actual boundary-conditioned
interior. The intrinsic event still ignores all exterior paths.
The whole proof and all scalings are at the same finite mesh. -/
theorem orderedFKExteriorSlice_embedded_ge [Fintype W] [Fintype F] [Fintype G]
    (v : V ↪ W) (e : E ↪ F)
    (s d : E → V) (S D : F ⊕ G → W) (j : E → ℝ) (J : F ⊕ G → ℝ)
    (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ z, (v (s z) = S (.inl (e z)) ∧ v (d z) = D (.inl (e z))) ∨
      (v (s z) = D (.inl (e z)) ∧ v (d z) = S (.inl (e z))))
    (hF : ∀ z, j z = J (.inl (e z))) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight S D J) b)
    (A : (E → Bool) → Prop)
    (hA : ∀ ⦃x y⦄, x ≤ y → A x → A y) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d j) A ≤
      orderedFKWeightedEvent (fun x => fkBoundarySliceWeight S D J (x,b)) (fun x => A (x ∘ e)) := by
  classical
  let P (x : F → Bool) : Prop := A (x ∘ e)
  let B (x : E → Bool) : ℝ := if ¬A x then 1 else 0
  let B' (x : F → Bool) : ℝ := if ¬P x then 1 else 0
  have hB (x y) (h : x ≤ y) : B y ≤ B x := by
    by_cases hx : A x
    · simp [B,hx,hA h hx]
    · simp only [B,hx,not_false_eq_true,ite_true]
      split <;> norm_num
  have hB' : Antitone B' := by
    intro x y h
    by_cases hx : P x
    · have hy : P y := hA (fun i => h (e i)) hx
      simp [B',hx,hy]
    · simp only [B',hx,not_false_eq_true,ite_true]
      split <;> norm_num
  have hSmall := orderedFKAverage_injective_decreasing v e s d (S ∘ Sum.inl) (D ∘ Sum.inl)
    j (J ∘ Sum.inl) hE hF (fun z => hJ (.inl z)) B hB (fun x => by unfold B; split <;> norm_num)
  have hBig := orderedFKIntrinsicSlice_decreasing_le_free S D J hJ b hb B' hB'
    (fun x => by unfold B'; split <;> norm_num)
  have hBB : (fun x => B (x ∘ e)) = B' := by
    funext x
    by_cases h : A (x ∘ e) <;> simp [B,B',P,h]
  rw [hBB] at hSmall
  have hBound := hBig.trans hSmall
  have hS : orderedFKWeightedEvent (fkFreeBondMarginal s d j) (fun x => ¬A x) =
      fkFreeAverage s d j B := by
    rw [orderedFKWeightedEvent_eq_average]
    congr 1
    funext x
    by_cases hx : A x <;> simp [B,hx]
  have hT : orderedFKWeightedEvent (fun x => fkBoundarySliceWeight S D J (x,b)) (fun x => ¬P x) =
      finiteSliceMean (fkBoundarySliceWeight S D J) (fun x => B' x.1) b := by
    rw [orderedFKWeightedEvent_eq_slice]
    congr 1
    funext x
    by_cases hx : P x.1 <;> simp [B',hx]
  rw [← hS,← hT,orderedFKWeightedEvent_complement _ (ne_of_gt hb),
    orderedFKWeightedEvent_complement _ (ne_of_gt (fkFreePartition_pos s d j (fun z => hF z ▸ hJ (.inl (e z)))))] at hBound
  linarith only [hBound]

end TFIMCKG
