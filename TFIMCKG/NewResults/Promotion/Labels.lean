module

public import TFIMCKG.NewResults.Skeleton.Admissible

/-!
# Coloring the charged shapes

Appendix J.3.3, p. 124, L5012–5015. A compatible coloring gives one
bit to every component mask. Summing the bits of the charged masks
computes the seam charge tested by that coloring.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} (s d : E → V) (c : V → Bool)

/-- Whether the shape contains a vertex colored true. -/
def shapeLabel (P : E → Bool) : Bool :=
  decide (∃ x ∈ shapeVertices s d P, c x = true)

variable {s d c} {P Q p : E → Bool}

private theorem color_eq_of_mem_partEdges (hc : fkColorCompatible s d Q c)
    {i : OddPart s d Q} {x : V} (hx : x ∈ shapeVertices s d (partEdges s d Q i)) :
    c x = fkClusterColorEquiv s d Q ⟨c,hc⟩ i := by
  have he : oddPart s d Q x = i := by
    obtain ⟨e,he,hs | hd⟩ := hx
    · exact hs ▸ (partEdges_eq_true s d Q he).1
    · exact hd ▸ (partEdges_eq_true s d Q he).2
  exact congrArg (fkClusterColorEquiv s d Q ⟨c,hc⟩) he

private theorem shapeLabel_partEdges (hc : fkColorCompatible s d Q c)
    {i : OddPart s d Q} {x : V} (hx : x ∈ shapeVertices s d (partEdges s d Q i)) :
    shapeLabel s d c (partEdges s d Q i) = fkClusterColorEquiv s d Q ⟨c,hc⟩ i := by
  rw [Bool.eq_iff_iff, shapeLabel, decide_eq_true_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (color_eq_of_mem_partEdges hc hy).symm.trans h
  · exact fun h => ⟨x,hx,(color_eq_of_mem_partEdges hc hx).trans h⟩

variable [Fintype V] [Fintype E]

/-- Every incident vertex of a charged shape gives its label. -/
theorem shapeLabel_eq_of_mem_chargedShapes (hc : fkColorCompatible s d Q c)
    (hP : P ∈ chargedShapes s d Q p) {x : V} (hx : x ∈ shapeVertices s d P) :
    shapeLabel s d c P = c x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hP
  exact (shapeLabel_partEdges hc hx).trans (color_eq_of_mem_partEdges hc hx).symm

/-- Uncharged components vanish, while each charged mask contributes once. -/
theorem sum_shapeLabel_chargedShapes (hc : fkColorCompatible s d Q c) (p : E → Bool) :
    (∑ P ∈ chargedShapes s d Q p, binaryBit (shapeLabel s d c P)) =
      ∑ e, binaryBit (Q e) * binaryBit (p e) * binaryBit (c (s e)) := by
  have hi := (card_chargedShapes s d Q p).trans (chargedCount_eq_card s d Q p)
  unfold chargedShapes at hi ⊢
  rw [sum_image (injOn_of_card_image_eq hi), sum_filter]
  let a := binaryBit ∘ fkClusterColorEquiv s d Q ⟨c,hc⟩
  refine Eq.trans ?_ (partCharge_sum s d Q p a)
  refine sum_congr rfl fun i _ => ?_
  by_cases h : partCharge s d Q p i = 0
  · rw [ite_eq_right (not_not.mpr h), h, zero_mul]
  obtain ⟨e,he⟩ := exists_edge_of_seamCharge_ne_zero (P := partEdges s d Q i) (p := p) h
  have hx : s e ∈ shapeVertices s d (partEdges s d Q i) := ⟨e,he,Or.inl rfl⟩
  rw [ite_eq_left h, shapeLabel_partEdges hc hx, (simonBit_eq_zero_or_one _).resolve_left h, one_mul]
  rfl

end TFIMCKG
