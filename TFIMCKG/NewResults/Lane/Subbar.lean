module

public import TFIMCKG.NewResults.Lane.Strip
public import TFIMCKG.NewResults.Lane.Place

/-!
# From an extended arm to a crossing of a subbar

Appendix J.8.4, p. 137, L5341. Shift the extended test if its far
end would wrap across the chart cut. Only the clipped path belongs
to the subbar. The width uses b sites including both end columns.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {L M a b : ℕ} [NeZero L] {K g ε : ℝ}
  (o : CylinderVertex L L) (i : Bool)

/-- A passage through the designated faces of a rectangle. -/
def Bar {R E : Type} (s d : E → R) (x y : R → ℕ) (l r f t : ℕ)
    (U : GraphFKEdge R E M → Bool) : Prop :=
  Pass s d U (box x y l r f t) (tip x y l f t) (tip x y r f t)

abbrev High (K g : ℝ) (P : CylinderShape L L M → Prop) (c : ℝ) :=
  Likely (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) P c

omit [NeZero L] in
theorem meshNonneg (hK : 0 ≤ K) (hg : 0 < g) :
    0 ≤ graphFKCoupling (V := CylinderVertex L L) M
      (cylinderCoupling (w := L) (h := L) K K K) g :=
  graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)

variable [NeZero (a+b+a)]

theorem subbar (hK : 0 ≤ K) (hg : 0 < g) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hL : 4*(a+b+a)+4 ≤ L)
    (ht : ∀ z : CylinderVertex L L, ∀ j, armTestFailure a b M z j K g < ε)
    {l r f : ℕ} (hl : l ≤ r) (hr : r < l+a) (hu : r+1 < L) (hf : f+b < L) :
    High (L := L) (M := M) K g
      (Bar cylinderSrc cylinderDst (axis o i) (axis o (!i)) l r f (f+b-1)) ε := by
  let c := min l (L-1-a)
  have hc : c ≤ l := min_le_left ..
  have he : c+a < L := by unfold c; omega
  have hd : r < c+a := by unfold c; omega
  obtain ⟨z,j,h⟩ := arm_placement a b M o i c f ha hb hL he.le hf.le
  have hp : High K g (armTest a b M z j) ε := (ht z j).le
  apply hp.mono (meshNonneg hK hg)
  intro U hU
  obtain ⟨x,y,hx,hy,hp⟩ := h U hU
  change axis o i x.1 = c at hx
  change axis o i y.1 + 1 = c+a at hy
  have hs := (axis_grid o i).unit M
  obtain ⟨u,v,h₁,h₂,hc'⟩ := hp.clip (hs.mono (by
    intro w hw
    change c ≤ axis o i w.1 ∧ axis o i w.1 < c+a ∧
      f ≤ axis o (!i) w.1 ∧ axis o (!i) w.1 < f+b at hw
    exact ⟨by omega,by omega⟩)) (hx.le.trans hc) hl
      (by dsimp; omega)
  have hw (z : GraphFKVertex (CylinderVertex L L) M)
      (h : f ≤ axis o (!i) z.1 ∧ axis o (!i) z.1 < f+b) :
      f ≤ axis o (!i) z.1 ∧ axis o (!i) z.1 ≤ f+b-1 := by omega
  exact ⟨u,v,⟨h₁,hw _ hc'.left.1.2.2⟩,⟨h₂,hw _ hc'.right.1.2.2⟩,
    hc'.mono fun w h => ⟨h.2.1,h.2.2,hw w h.1.2.2⟩⟩

end TFIMCKG.Lane
