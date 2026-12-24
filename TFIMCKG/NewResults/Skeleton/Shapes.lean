module

public import TFIMCKG.NewResults.Charge.Root

/-!
# Shapes of charged components

Appendix J.2.1, p. 119, L4861–4874. The full edge masks distinguish
the charged components. Removing one such mask leaves all other charged
masks unchanged, including the shapes of components with several cycles.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} (s d : E → V)

theorem exteriorSpinXor_involutive (P : E → Bool) : Function.Involutive (exteriorSpinXor P) := by
  intro Q
  funext e
  simp [exteriorSpinXor]

private theorem rootEdges_xor_rootEdges (Q : E → Bool) (x y : V)
    (h : rootEdges s d Q x ≠ rootEdges s d Q y) :
    rootEdges s d (exteriorSpinXor (rootEdges s d Q x) Q) y = rootEdges s d Q y := by
  have hxy : oddPart s d Q x ≠ oddPart s d Q y :=
    fun he => h (congrArg (partEdges s d Q) he)
  let T := exteriorSpinXor (rootEdges s d Q x) Q
  have hout (e : E) (he : exteriorSpinXor (rootEdges s d Q y) T e = true) :
      oddPart s d (rootEdges s d Q y) (s e) ≠ oddPart s d (rootEdges s d Q y) y ∧
      oddPart s d (rootEdges s d Q y) (d e) ≠ oddPart s d (rootEdges s d Q y) y := by
    simp only [ne_eq, oddPart_rootEdges]
    apply xor_rootEdges_outside
    by_cases hs : oddPart s d Q (s e) = oddPart s d Q x
    · have ht : T e = false := by simp only [T, xor_rootEdges_eq, hs, ↓reduceIte]
      simp [exteriorSpinXor, ht, rootEdges, partEdges, hs, hxy] at he
    · have ht : T e = Q e := by simp only [T, xor_rootEdges_eq, hs, ↓reduceIte]
      simpa only [exteriorSpinXor, ht] using he
  have hi := rootEdges_xor s d y (rootEdges_idem s d Q y) hout
  rw [exteriorSpinXor_involutive _ T] at hi
  exact hi

variable [Fintype E]

theorem exists_edge_of_seamCharge_ne_zero {P p : E → Bool} (h : seamCharge P p ≠ 0) :
    ∃ e, P e = true := by
  by_contra! hn
  apply h
  simp [seamCharge, hn]

variable [Fintype V] (Q p : E → Bool)

/-- Full individual edge sets of the components of nonzero seam parity. -/
def chargedShapes : Finset (E → Bool) :=
  ((Finset.univ : Finset (OddPart s d Q)).filter fun i => partCharge s d Q p i ≠ 0).image
    (partEdges s d Q)

theorem card_chargedShapes : (chargedShapes s d Q p).card = chargedCount s d Q p := by
  rw [chargedCount_eq_card, chargedShapes]
  refine Finset.card_image_of_injOn ?_
  intro i hi j _ h
  obtain ⟨e, he⟩ := exists_edge_of_seamCharge_ne_zero
    (P := partEdges s d Q i) (p := p) (Finset.mem_filter.mp hi).2
  exact (partEdges_eq_true s d Q he).1.symm.trans
    (partEdges_eq_true s d Q (i := j) (e := e) (h ▸ he)).1

theorem mem_chargedShapes {P : E → Bool} :
    P ∈ chargedShapes s d Q p ↔
      seamCharge P p ≠ 0 ∧ ∃ x, rootEdges s d Q x = P := by
  constructor
  · intro hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨(Finset.mem_filter.mp hi).2, i.out, ?_⟩
    exact congrArg (partEdges s d Q) (Quotient.out_eq i)
  · rintro ⟨hc, x, rfl⟩
    exact Finset.mem_image.mpr ⟨oddPart s d Q x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hc⟩, rfl⟩

theorem rootEdges_of_mem_chargedShapes {P : E → Bool} (hP : P ∈ chargedShapes s d Q p)
    {e : E} (he : P e = true) : rootEdges s d Q (s e) = P := by
  obtain ⟨_, x, rfl⟩ := (mem_chargedShapes s d Q p).mp hP
  exact congrArg (partEdges s d Q)
    (partEdges_eq_true s d Q (i := oddPart s d Q x) (e := e) he).1

theorem cycle_of_mem_chargedShapes (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0)
    {P : E → Bool} (hP : P ∈ chargedShapes s d Q p) :
    binaryIncidence s d (binaryBit ∘ P) = 0 := by
  obtain ⟨_, x, rfl⟩ := (mem_chargedShapes s d Q p).mp hP
  exact partEdges_cycle s d Q hQ (oddPart s d Q x)

theorem chargedShapes_xor {P : E → Bool} (hP : P ∈ chargedShapes s d Q p) :
    chargedShapes s d (exteriorSpinXor P Q) p = (chargedShapes s d Q p).erase P := by
  obtain ⟨hc, x, rfl⟩ := (mem_chargedShapes s d Q p).mp hP
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro A hA
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hA
    obtain ⟨ha, y, rfl⟩ := (mem_chargedShapes s d Q p).mp hm
    exact (mem_chargedShapes s d _ p).mpr ⟨ha, y, rootEdges_xor_rootEdges s d Q x y hn.symm⟩
  · have h := chargedCount_rootEdges s d Q x p
    rw [ite_eq_left hc, ← card_chargedShapes, ← card_chargedShapes] at h
    have he := Finset.card_erase_add_one hP
    omega

end TFIMCKG
