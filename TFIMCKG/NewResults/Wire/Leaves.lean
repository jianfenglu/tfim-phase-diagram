module

public import TFIMCKG.NewResults.Wire.Fork
public import TFIMCKG.NewResults.Wire.Physical
import TFIMCKG.NewResults.Wire.Centers
import TFIMCKG.NewResults.Wire.Count

/-!
# Counting encounters by occupied spatial exits

Appendix J.9.3, p. 140, L5389. Index the leaves by occupied crossing
labels, including their time coordinates. Use the endpoint inside the
window for each leaf. Two different labels can have the same endpoint.
A two-layer margin ensures none of these endpoints lies in a trial box.
-/

public section
namespace TFIMCKG.Wire
open Finset Glue
open scoped Classical

variable {w n : ℕ} [NeZero w] [NeZero n] (M : ℕ) (z : CylinderVertex w n) (R : ℕ)

/-- A single spatial or temporal step stays in the enlarged window. -/
theorem window_deep (U : CylinderShape w n M) (x) (hx : x ∈ window M z R) (y e)
    (he : Step (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U x y e) :
    y ∈ window M z (R+2) := by
  rcases e with ⟨f,t⟩ | ⟨p,t⟩ <;> rcases he.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (centeredBox_neighbor (z := z) (s := R) f).1 hx
  · exact (centeredBox_neighbor (z := z) (s := R) f).2 hx
  · exact centeredBox_mono z (Nat.le_add_right R 2) hx
  exact centeredBox_mono z (Nat.le_add_right R 2) hx

/-- Count only occupied labels on the prescribed spatial rim. The rim
may contain extra bonds, including bonds entirely within the window. -/
theorem fork_count {I : Type} [Fintype I] (S : Finset (CylinderEdge w n))
    (hS : ∀ e, ¬ (cylinderSrc e ∈ centeredBox z (R+2) ↔
      cylinderDst e ∈ centeredBox z (R+2)) → e ∈ S)
    (D : I → Set (GraphFKVertex (CylinderVertex w n) M))
    (hsub : ∀ i, D i ⊆ window M z R) (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (U : CylinderShape w n M) :
    (univ.filter (fun i => Fork (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      U (D i) (window M z (R+2)))).card ≤
      2 * ((S ×ˢ univ).filter (fun p : CylinderEdge w n × Fin (M+1) =>
        U (.inl p) = true)).card := by
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := n))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := n))
  let H := window M z (R+2)
  let X := univ.filter fun i => Fork s d U (D i) H
  let T := (S ×ˢ univ).filter fun p : CylinderEdge w n × Fin (M+1) => U (.inl p) = true
  let L := T.filter fun p => ¬ (s (.inl p) ∈ H ↔ d (.inl p) ∈ H)
  let leaf (l : L) := if s (.inl l.val) ∈ H then s (.inl l.val) else d (.inl l.val)
  have hout (i : X) (l : L) : leaf l ∉ D i.val := by
    intro h
    have hx := hsub i.val h
    obtain ⟨hl,hcross⟩ := mem_filter.mp l.property
    have hu := (mem_filter.mp hl).2
    by_cases hs : s (.inl l.val) ∈ H
    · simp only [leaf,hs,ite_true] at hx
      have hd : d (.inl l.val) ∈ H :=
        window_deep M z R U _ hx _ (.inl l.val) ⟨hu,.inl ⟨rfl,rfl⟩⟩
      exact hcross ⟨fun _ => hd,fun _ => hs⟩
    simp only [leaf,hs,ite_false] at hx
    exact hs (window_deep M z R U _ hx _ (.inl l.val) ⟨hu,.inr ⟨rfl,rfl⟩⟩)
  have asLeaf (x y) (hx : x ∈ H) (hy : y ∉ H) (he : ∃ e, Step s d U x y e) :
      ∃ l : L, leaf l = x := by
    obtain ⟨⟨f,t⟩ | ⟨p,t⟩,he⟩ := he
    · have hc : ¬ (s (.inl (f,t)) ∈ H ↔ d (.inl (f,t)) ∈ H) := by
        rcases he.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact fun h => hy (h.mp hx)
        exact fun h => hy (h.mpr hx)
      have ht : (f,t) ∈ T := mem_filter.mpr
        ⟨mem_product.mpr ⟨hS f hc,mem_univ _⟩,he.1⟩
      refine ⟨⟨(f,t),mem_filter.mpr ⟨ht,hc⟩⟩,?_⟩
      rcases he.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ite_eq_left hx
      exact ite_eq_right hy
    rcases he.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact (hy hx).elim
  have isFork (i : X) : Fork s d U (D i.val) H := (mem_filter.mp i.property).2
  have bound : Fintype.card X ≤ 2 * Fintype.card L := by
    refine encounter_count s d U H leaf (fun i : X => D i.val)
      (fun i => (hsub i.val).trans (window_mono _ _ (Nat.le_add_right R 2)))
      (fun i j hij => hdis (fun h => hij (Subtype.ext h))) hout (fun i => (isFork i).1) ?_
    intro i
    obtain ⟨a,ha,u,v,hu,hsep⟩ := (isFork i).2
    choose f hf using fun k => asLeaf _ _ (hu k).1.right (hu k).2.2 (hu k).2.1
    refine ⟨a,ha,f,fun k => ⟨hout i _,?_⟩,fun j k hjk => ?_⟩
    · rw [hf k]
      exact (hu k).1
    simpa only [hf] using hsep hjk
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))

end TFIMCKG.Wire
