module

public import TFIMCKG.NewResults.Skeleton.Shapes
public import TFIMCKG.NewResults.Charge.Peel

/-!
# Deleting the vertices of selected shapes

Appendix J.2.1, p. 119, L4866–4879. Distinct masks in the same charged
family occupy disjoint sets of vertices. Restricting to the free vertices
implements the induced complement, including for loops and parallel edges.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} (s d : E → V)

/-- Union of the individual edge masks. -/
def shapeUnion (F : Finset (E → Bool)) (e : E) : Bool := decide (∃ P ∈ F, P e = true)

/-- Vertices incident to no selected edge. -/
def shapeFree (F : Finset (E → Bool)) : Set V :=
  {v | ∀ e, shapeUnion F e = true → s e ≠ v ∧ d e ≠ v}

theorem shapeUnion_eq_true (F : Finset (E → Bool)) (e : E) :
    shapeUnion F e = true ↔ ∃ P ∈ F, P e = true :=
  by simp only [shapeUnion, decide_eq_true_eq]

@[simp] theorem shapeUnion_empty : shapeUnion (∅ : Finset (E → Bool)) = fun _ => false := by
  funext e
  simp [shapeUnion]

@[simp] theorem shapeFree_empty : shapeFree s d ∅ = Set.univ := by
  ext v
  simp [shapeFree]

theorem simonInsideWeight_shapeFree_empty (J : E → ℝ) :
    simonInsideWeight s d (shapeFree s d ∅) J = J := by
  funext e
  simp [simonInsideWeight]

variable [Fintype E] {P : E → Bool} {a : E}

theorem shapeUnion_insert_eq_true (F : Finset (E → Bool)) (e : E) :
    shapeUnion (insert P F) e = true ↔ P e = true ∨ shapeUnion F e = true := by
  simp only [shapeUnion_eq_true, Finset.exists_mem_insert]

private theorem shapeFree_insert_iff (F : Finset (E → Bool)) (ha : P a = true)
    (hP : rootEdges s d P (s a) = P) (y : V) :
    y ∈ shapeFree s d (insert P F) ↔
      oddPart s d P y ≠ oddPart s d P (s a) ∧ y ∈ shapeFree s d F := by
  constructor
  · intro hy
    have h (e : E) (he : P e = true) :=
      hy e ((shapeUnion_insert_eq_true F e).mpr (Or.inl he))
    refine ⟨fun hxy => ?_, fun e he => hy e ((shapeUnion_insert_eq_true F e).mpr (Or.inr he))⟩
    have hc : fkColorCompatible s d P (fun v => decide (v = y)) := by
      intro e he
      simp [(h e he).1, (h e he).2]
    have hh := fkIntrinsicConnected_color_eq hc (Quotient.exact hxy.symm)
    exact (h a ha).1 (of_decide_eq_true (hh.trans (decide_eq_true rfl)))
  · rintro ⟨hn, hy⟩ e he
    rcases (shapeUnion_insert_eq_true F e).mp he with hp | hf
    · have h := partEdges_eq_true s d P (i := oddPart s d P (s a)) (e := e)
        (show rootEdges s d P (s a) e = true by rw [hP, hp])
      exact ⟨fun hs => hn (hs ▸ h.1), fun hd => hn (hd ▸ h.2)⟩
    · exact hy e hf

theorem simonInsideWeight_shapeFree_insert (J : E → ℝ) (F : Finset (E → Bool))
    (ha : P a = true) (hP : rootEdges s d P (s a) = P) :
    simonInsideWeight s d (shapeFree s d F) (afterRoot s d J (s a) P) =
      simonInsideWeight s d (shapeFree s d (insert P F)) J := by
  funext e
  simp only [afterRoot, simonInsideWeight, Set.mem_ofPred_eq, shapeFree_insert_iff s d F ha hP]
  split_ifs <;> tauto

variable [Fintype V] (R p : E → Bool)

theorem rootEdges_self_of_mem_chargedShapes (hP : P ∈ chargedShapes s d R p) (ha : P a = true) :
    rootEdges s d P (s a) = P := by
  rw [← rootEdges_of_mem_chargedShapes s d R p hP ha]
  exact rootEdges_idem s d R (s a)

theorem chargedShapes_outside (hP : P ∈ chargedShapes s d R p) (ha : P a = true)
    {A : E → Bool} (hA : A ∈ chargedShapes s d R p) (hn : A ≠ P) {e : E} (he : A e = true) :
    oddPart s d P (s e) ≠ oddPart s d P (s a) ∧
      oddPart s d P (d e) ≠ oddPart s d P (s a) := by
  have h := rootEdges_of_mem_chargedShapes s d R p hP ha
  obtain ⟨_, y, rfl⟩ := (mem_chargedShapes s d R p).mp hA
  have hy : oddPart s d R y ≠ oddPart s d R (s a) :=
    fun hh => hn ((congrArg (partEdges s d R) hh).trans h)
  have hh := partEdges_eq_true s d R (i := oddPart s d R y) (e := e) he
  rw [← h]
  simp only [ne_eq, oddPart_rootEdges, hh.1, hh.2, hy, not_false_eq_true, and_self]

theorem shapeUnion_outside (F : Finset (E → Bool)) (hP : P ∈ chargedShapes s d R p)
    (ha : P a = true) (hn : P ∉ F) (hF : F ⊆ chargedShapes s d R p) (e : E)
    (he : shapeUnion F e = true) :
    oddPart s d P (s e) ≠ oddPart s d P (s a) ∧
      oddPart s d P (d e) ≠ oddPart s d P (s a) := by
  obtain ⟨A, hA, he⟩ := (shapeUnion_eq_true F e).mp he
  exact chargedShapes_outside s d R p hP ha (hF hA) (fun h => hn (h ▸ hA)) he

theorem shapeUnion_insert (F : Finset (E → Bool)) (hP : P ∈ chargedShapes s d R p)
    (hn : P ∉ F) (hF : F ⊆ chargedShapes s d R p) :
    shapeUnion (insert P F) = exteriorSpinXor P (shapeUnion F) := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [shapeUnion_insert_eq_true]
  by_cases he : P e = true
  · have h : shapeUnion F e ≠ true :=
      fun hf => (shapeUnion_outside s d R p F hP he hn hF e hf).1 rfl
    simp [exteriorSpinXor, he, h]
  · simp [exteriorSpinXor, he]

/-- A compatible family is its own charged family when viewed as a single mask. -/
theorem chargedShapes_shapeUnion (F : Finset (E → Bool)) (hF : F ⊆ chargedShapes s d R p) :
    chargedShapes s d (shapeUnion F) p = F := by
  induction F using Finset.induction_on with
  | empty =>
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro A h
    obtain ⟨hc, x, rfl⟩ := (mem_chargedShapes s d _ p).mp h
    apply hc
    simp [rootEdges, partEdges, seamCharge]
  | @insert P F hn ih =>
    obtain ⟨hP, hF⟩ := Finset.insert_subset_iff.mp hF
    have hc := ((mem_chargedShapes s d R p).mp hP).1
    obtain ⟨a, ha⟩ := exists_edge_of_seamCharge_ne_zero hc
    have hx := rootEdges_xor s d (s a) (rootEdges_self_of_mem_chargedShapes s d R p hP ha)
      (shapeUnion_outside s d R p F hP ha hn hF)
    rw [shapeUnion_insert s d R p F hP hn hF]
    have hm := (mem_chargedShapes s d _ p).mpr ⟨hc, s a, hx⟩
    have he := chargedShapes_xor s d _ p hm
    rw [exteriorSpinXor_involutive, ih hF] at he
    exact (Finset.insert_erase hm).symm.trans (congrArg (insert P) he.symm)

theorem shapeUnion_cycle (F : Finset (E → Bool))
    (hR : binaryIncidence s d (binaryBit ∘ R) = 0) (hF : F ⊆ chargedShapes s d R p) :
    binaryIncidence s d (binaryBit ∘ shapeUnion F) = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    have h : binaryBit ∘ shapeUnion (∅ : Finset (E → Bool)) = 0 := by
      funext e
      simp
    rw [h, map_zero]
  | @insert P F hn ih =>
    obtain ⟨hP, hF⟩ := Finset.insert_subset_iff.mp hF
    rw [shapeUnion_insert s d R p F hP hn hF, binaryIncidence_xor,
      cycle_of_mem_chargedShapes s d R p hR hP, zero_add, ih hF]

end TFIMCKG
