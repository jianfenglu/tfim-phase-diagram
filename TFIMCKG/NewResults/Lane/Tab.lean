module

public import TFIMCKG.NewResults.Lane.Arch
public import TFIMCKG.NewResults.Target.Coins

/-!
# Forced contacts at the ends of a lane

Appendix J.8.3–4, L5333–5349. At low levels the two ends have
a horizontal buffer. A passage must first travel up its own end
through the full target height. The contact is on the connected
physical footprint of that ascent.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {L M d i j l r : ℕ} {x y : CylinderVertex L L → ℕ}
  {U P : CylinderShape L L M} {H : Set (CylinderVertex L L)}
  {a b : GraphFKVertex (CylinderVertex L L) M}
  {X : Set (GraphFKVertex (CylinderVertex L L) M)}

/-- The physical target contains a path across the entire strip. -/
def Across (x y : CylinderVertex L L → ℕ) (d i j : ℕ) (P : CylinderShape L L M)
    (X : Set (GraphFKVertex (CylinderVertex L L) M)) : Prop :=
  ∃ u v, x u.1 = i ∧ x v.1 = j ∧ Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    P (X ∩ (Prod.fst ⁻¹' box x y i j d (20*d))) u v

theorem ascent (hg : Grid cylinderSrc cylinderDst H x y) (hd : 1 ≤ d)
    (ha : a.1 ∈ tip y x d l r) (hb : ¬ (l ≤ x b.1 ∧ x b.1 ≤ r))
    (hs : ∀ z ∈ H, y z ≤ 20*d → l ≤ x z+1 → x z ≤ r+1 →
      l ≤ x z ∧ x z ≤ r ∧ d ≤ y z)
    (hp : Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (Prod.fst ⁻¹' H) a b) :
    ∃ v, y v.1 = 20*d ∧ Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U
      (Prod.fst ⁻¹' (H ∩ box x y l r d (20*d))) a v := by
  obtain ⟨ha,h₁,h₂⟩ := ha
  let S := {v : GraphFKVertex (CylinderVertex L L) M |
    l ≤ x v.1 ∧ x v.1 ≤ r ∧ y v.1 < 20*d}
  obtain ⟨e,u,v,hu,he,hv,hv'⟩ := hp.first (H := S) ⟨h₁,h₂,by omega⟩
    (fun h => hb ⟨h.1,h.2.1⟩)
  obtain ⟨h₃,h₄,h₅⟩ := hu.right.2
  have h₆ : x u.1 ≤ x v.1 + 1 := (hg.unit M).step he.symm hv hu.right.1
  have h₇ : x v.1 ≤ x u.1 + 1 := (hg.unit M).step he hu.right.1 hv
  have h₈ : y v.1 ≤ y u.1 + 1 := (hg.swap.unit M).step he hu.right.1 hv
  obtain ⟨h₉,h₁₀,h₁₁⟩ := hs _ hv (by omega) (by omega) (by omega)
  have hev : y v.1 = 20*d :=
    le_antisymm (by omega) (le_of_not_gt (fun h => hv' ⟨h₉,h₁₀,h⟩))
  have hi : (Prod.fst ⁻¹' H) ∩ S ⊆ Prod.fst ⁻¹' (H ∩ box x y l r d (20*d)) := by
    rintro p ⟨hp,h₀,h₁,h₂⟩
    have ht := hs p.1 hp h₂.le (by omega) (by omega)
    exact ⟨hp,h₀,h₁,ht.2.2,h₂.le⟩
  exact ⟨v,hev,(hu.mono hi).trans (he.via (hi hu.right) ⟨hv,h₉,h₁₀,h₁₁,hev.le⟩)⟩

theorem Across.hit (h : Across x y d i j P X)
    (hg : Grid cylinderSrc cylinderDst (box x y i j d (20*d)) x y)
    (hl : i ≤ l) (hr : r ≤ j) (hw : l ≤ r) (hd : 1 ≤ d)
    (hG : Grid cylinderSrc cylinderDst H x y)
    (ha : a.1 ∈ tip y x d l r) (hb : ¬ (l ≤ x b.1 ∧ x b.1 ≤ r))
    (hs : ∀ z ∈ H, y z ≤ 20*d → l ≤ x z+1 → x z ≤ r+1 →
      l ≤ x z ∧ x z ≤ r ∧ d ≤ y z)
    (hp : Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (Prod.fst ⁻¹' H) a b) :
    ∃ p, p.1 ∈ targetRods X ∧ l ≤ x p.1 ∧ x p.1 ≤ r ∧
      Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (Prod.fst ⁻¹' H) a p := by
  obtain ⟨u,v,hu,hv,hc⟩ := h
  obtain ⟨w,hw',hp'⟩ := ascent hG hd ha hb hs hp
  obtain ⟨Q,hQ,_,hwQ,hq⟩ := hp'.footprint
  have hinc : Q ⊆ Prod.fst ⁻¹' box x y l r d (20*d) := fun _ h => (hQ h).2
  obtain ⟨p,hp,q,hq',he⟩ := hg.touch hw (fun _ h _ _ => h.2.2)
    Set.inter_subset_right (hinc.trans (Set.preimage_mono (box_mono hl hr le_rfl le_rfl)))
    hinc (hu.le.trans hl) (hr.trans hv.ge) ha.1 hw' hc (hq w hwQ)
  exact ⟨p,⟨q,hq'.1,he.symm⟩,(hinc hp).1,(hinc hp).2.1,
    (hq _ hp).mono (fun _ h => (hQ h).1)⟩

end TFIMCKG.Lane
