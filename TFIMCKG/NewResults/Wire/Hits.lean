module

public import TFIMCKG.NewResults.Wire.Law

/-!
# Escaping flagged rods after wiring

Appendix J.9.3, p. 140, L5391. The suffix of a path after its last
exit is unaffected by internal changes. For two disjoint wired sets,
the same argument at their union gives a path from one prescribed rod
that avoids the other set entirely.
-/

@[expose] public section
namespace TFIMCKG.Wire
open Glue

section Paths

variable {V E : Type} {s d : E → V} {U W : E → Bool} {D F H : Set V} {x y : V}

/-- Wiring a box lets every vertex in it use the final departure of
any old escape from the box. -/
theorem Solid.escapes_of_agree (hs : Solid s d W D) (ha : Agree s d U W D)
    (hd : D ⊆ H) (hx : x ∈ D) (hy : y ∈ D) (he : Escapes s d U H x) :
    Escapes s d W H y := by
  obtain ⟨z,hz,hc⟩ := he
  obtain ⟨e,u,v,hu,hstep,hv⟩ := (Via.univ_iff.mpr hc).last hx (fun h => hz (hd h))
  exact ⟨z,hz,.trans _ _ _ (hs y hy u hu.2).connected
    (.trans _ _ _ (ha.step hstep hv.left.2).connected (ha.via hv).connected)⟩

/-- One of two wired boxes can escape without visiting the other.
The proof retains the physical crossing label at the last exit. -/
theorem Solid.escapes_avoiding_or (hD : Solid s d U D) (hF : Solid s d U F)
    (hd : Disjoint D F) (h₁ : D ⊆ H) (h₂ : F ⊆ H)
    (hx : x ∈ D) (hy : y ∈ F) (he : Escapes s d U H x) :
    To s d U (Set.univ \ F) x Hᶜ ∨ To s d U (Set.univ \ D) y Hᶜ := by
  obtain ⟨z,hz,hc⟩ := he
  have hz' : z ∉ D ∪ F := fun h => hz ((Set.union_subset h₁ h₂) h)
  obtain ⟨e,u,v,hu,hstep,hv⟩ := (Via.univ_iff.mpr hc).last (Or.inl hx : x ∈ D ∪ F) hz'
  have finish {B C : Set V} {p : V} (hs : Solid s d U B) (hbc : Disjoint B C)
      (hc : C ⊆ D ∪ F) (hp : p ∈ B) (hb : u ∈ B) : To s d U (Set.univ \ C) p Hᶜ := by
    have hsub : B ⊆ Set.univ \ C := fun _ h => ⟨Set.mem_univ _,Set.disjoint_left.mp hbc h⟩
    have htail : Via s d U (Set.univ \ C) v z :=
      hv.mono fun _ h => ⟨h.1,fun h' => h.2 (hc h')⟩
    exact ⟨z,hz,((hs p hp u hb).mono hsub).trans
      ((hstep.via (hsub hb) htail.left).trans htail)⟩
  exact hu.2.imp (finish hD hd Set.subset_union_right hx)
    (finish hF hd.symm Set.subset_union_left hy)

end Paths

variable {w n M r t : ℕ} {z x a : CylinderVertex w n} {U W : CylinderShape w n M}

/-- An entirely open vertical rod connected to a vertex outside the window. -/
def Hit (z : CylinderVertex w n) (t : ℕ) (x : CylinderVertex w n)
    (U : CylinderShape w n M) : Prop :=
  (∀ j, U (.inr (x,j)) = true) ∧
    Escapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z t) (x,0)

/-- A hit with an escape that avoids the wired window was already present
in the original support. Its entire vertical rod is outside that window. -/
theorem Hit.of_avoiding (h : Hit z t x W)
    (ha : Agree (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U W (window M a r))
    (hv : To (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) W
      (Set.univ \ window M a r) (x,0) (window M z t)ᶜ) : Hit z t x U := by
  obtain ⟨y,hy,hp⟩ := hv
  have hx : x ∉ centeredBox a r := hp.left.2
  exact ⟨fun j => (ha (.inr (x,j)) (Or.inl hx)).trans (h.1 j),
    y,hy,(ha.symm.via hp).connected⟩

variable [NeZero w] [NeZero n]

theorem self_mem_window (x : CylinderVertex w n) (r : ℕ) (j : Fin (M+1)) :
    (x,j) ∈ window M x r := by
  change x ∈ centeredBox x r
  simp only [centeredBox,Set.mem_ofPred_eq,sub_self,Fin.val_zero,Nat.zero_le,true_or,and_self]

/-- Wiring a disk which met an escaping component produces a hit at its center. -/
theorem hit_of_wire (hd : window M x r ⊆ window M z t)
    (he : ∃ y ∈ window M x r,
      Escapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z t) y)
    (ha : Agree (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U W (window M x r))
    (hs : Solid (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) W (window M x r))
    (hf : allVertical (disk x r) W) : Hit z t x W := by
  obtain ⟨y,hy,hey⟩ := he
  have hx := self_mem_window (M := M) x r 0
  exact ⟨hf x ((mem_disk ..).mpr hx),hs.escapes_of_agree ha hd hy hx hey⟩

end TFIMCKG.Wire
