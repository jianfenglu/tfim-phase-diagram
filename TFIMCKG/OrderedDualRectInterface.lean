module
public import TFIMCKG.OrderedDualPrimalCut

/-! Literal rectangle interface graph. Dual links cross one
primal cut edge; the top and bottom outside faces are collapsed
to the two terminal vertices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

abbrev OrderedDualRectVertex (W H : ℕ) := Bool ⊕ (Fin W×Fin H)

def orderedDualRectForward (W H : ℕ) (f : ℕ→ℕ→Bool) :
    OrderedDualRectVertex W H → OrderedDualRectVertex W H → Prop
  | .inl false,.inr (x,y) => y.val=0 ∧ f x.val 0≠f (x.val+1) 0
  | .inr (x,y),.inl true => y.val+1=H ∧ f x.val H≠f (x.val+1) H
  | .inr (x,y),.inr (u,v) =>
      (u.val=x.val+1 ∧ v.val=y.val ∧ f u.val y.val≠f u.val (y.val+1)) ∨
      (u.val=x.val ∧ v.val=y.val+1 ∧ f x.val v.val≠f (x.val+1) v.val)
  | _,_ => False

def orderedDualRectGraph (W H : ℕ) (f : ℕ→ℕ→Bool) : SimpleGraph (OrderedDualRectVertex W H) where
  Adj u v := orderedDualRectForward W H f u v ∨ orderedDualRectForward W H f v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro v h
    change orderedDualRectForward W H f v v ∨ orderedDualRectForward W H f v v at h
    have h0 := h.elim id id
    rcases v with b|⟨x,y⟩
    · cases b <;> exact h0
    · change (_ = _+1 ∧ _ ∧ _) ∨ (_ ∧ _ = _+1 ∧ _) at h0
      rcases h0 with ⟨h,_,_⟩|⟨_,h,_⟩ <;> omega

/-- The actual bottom and top boundary degree identities plus the
literal four-side degree chart. The first two count the horizontal
cuts in a boundary row. The latter requires the two vertical side
columns to be monochromatic (as furnished by the primal cut). -/
def OrderedDualRectDegreeChart (W H : ℕ) (f : ℕ→ℕ→Bool) : Prop :=
  let G := orderedDualRectGraph W H f
  G.degree (.inl false) =
    ∑ x∈Finset.range W,orderedCutToggle (f x 0) (f (x+1) 0) ∧
  G.degree (.inl true) =
    ∑ x∈Finset.range W,orderedCutToggle (f x H) (f (x+1) H) ∧
  ∀ x : Fin W, ∀ y : Fin H,
    G.degree (.inr (x,y))=
      orderedCutToggle (f x.val y.val) (f (x.val+1) y.val)+
      orderedCutToggle (f (x.val+1) y.val) (f (x.val+1) (y.val+1))+
      orderedCutToggle (f (x.val+1) (y.val+1)) (f x.val (y.val+1))+
      orderedCutToggle (f x.val (y.val+1)) (f x.val y.val)

theorem orderedDual_rect_path_of_degree_chart (W H : ℕ) (f : ℕ→ℕ→Bool)
    (hChart : OrderedDualRectDegreeChart W H f)
    (hLeftRight : f 0 0≠f W 0) :
    ∃ p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true), p.IsPath := by
  apply orderedDual_path_of_two_odd
  · rw [hChart.1]
    exact orderedCut_row_odd W (fun x => f x 0) hLeftRight
  · rintro (b|⟨x,y⟩) h
    · cases b <;> simp
    · have hn := orderedCut_face_even (f x.val y.val) (f (x.val+1) y.val)
        (f (x.val+1) (y.val+1)) (f x.val (y.val+1))
      exact ((Nat.not_odd_iff_even.mpr ((hChart.2.2 x y).symm ▸ hn)) h).elim

end TFIMCKG
