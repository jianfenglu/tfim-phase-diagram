module

public import TFIMCKG.NewResults.Lane.Turn
public import TFIMCKG.NewResults.Lane.Grid

/-!
# A transverse strip in a lane

Appendix J.8.4, p. 137, L5343. The previous crossing may use the entire
enlarged region. Between the two specified levels the region must be
contained in the new strip. Neither the path nor its projection needs
to be simple.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {R E : Type} {M : ℕ} {s d : E → R}
  {U : GraphFKEdge R E M → Bool} {H X Y A Z : Set R}
  (x y : R → ℕ) (l r f t : ℕ)

/-- Closed intervals of sites, so l through r have r-l+1 levels. -/
def box : Set R := {v | l ≤ x v ∧ x v ≤ r ∧ f ≤ y v ∧ y v ≤ t}

def face (x : R → ℕ) (i : ℕ) : Set R := {v | x v = i}

/-- A terminal restricted to one interval on its supporting line. -/
def tip (x y : R → ℕ) (i f t : ℕ) : Set R := {v | x v = i ∧ f ≤ y v ∧ y v ≤ t}

theorem box_swap : box x y l r f t = box y x f t l r := by
  ext
  simp only [box,Set.mem_ofPred_eq]
  tauto

variable {x y l r f t}

theorem box_mono {l' r' f' t' : ℕ} (hl : l' ≤ l) (hr : r ≤ r') (hf : f' ≤ f) (ht : t ≤ t') :
    box x y l r f t ⊆ box x y l' r' f' t' :=
  fun _ h => ⟨hl.trans h.1,h.2.1.trans hr,hf.trans h.2.2.1,h.2.2.2.trans ht⟩

theorem Grid.touch (h : Grid s d H x y) (hl : l ≤ r)
    (hstrip : ∀ p ∈ H, l ≤ x p → x p ≤ r → f ≤ y p ∧ y p ≤ t)
    {C Q : Set (GraphFKVertex R M)} {a b u v : GraphFKVertex R M}
    (hc : C ⊆ Prod.fst ⁻¹' H) (hq : Q ⊆ Prod.fst ⁻¹' H)
    (hQ : Q ⊆ Prod.fst ⁻¹' box x y l r f t)
    (ha : x a.1 ≤ l) (hb : r ≤ x b.1) (hu : y u.1 = f) (hv : y v.1 = t)
    (hp : Via (graphFKSrc s) (graphFKDst d) U C a b)
    {W : GraphFKEdge R E M → Bool} (hk : Via (graphFKSrc s) (graphFKDst d) W Q u v) :
    ∃ p ∈ Q, ∃ q ∈ C, p.1 = q.1 := by
  obtain ⟨a',b',ha',hb',hp'⟩ := hp.clip ((h.unit M).mono hc) ha hl hb
  have hs : (C ∩ {v | l ≤ x v.1 ∧ x v.1 ≤ r}) ∪ Q ⊆ Prod.fst ⁻¹' H :=
    Set.union_subset (Set.inter_subset_left.trans hc) hq
  obtain ⟨p,hp,q,hq',hx,hy⟩ := hp'.grid_meet hk (x ∘ Prod.fst) (y ∘ Prod.fst) l r f t
    (fun w hw => hw.elim (fun hw => ⟨hw.2.1,hw.2.2,hstrip _ (hc hw.1) hw.2.1 hw.2.2⟩)
      (fun hw => hQ hw))
    (fun e ha hb => h.mesh e (hs ha) (hs hb)) ha' hb' hu hv
  exact ⟨q,hq',p,hp.1,(h.inj _ (hc hp.1) _ (hq hq') hx hy).symm⟩

/-- Either orientation is permitted for both pairs of terminals. -/
theorem Grid.cuts (h : Grid s d H x y) (hl : l ≤ r)
    (hs : ∀ p ∈ H, l ≤ x p → x p ≤ r → f ≤ y p ∧ y p ≤ t)
    (hB : box x y l r f t ⊆ H)
    (hXY : ∀ a ∈ X, ∀ b ∈ Y,
      (x a ≤ l ∧ r ≤ x b) ∨ (x b ≤ l ∧ r ≤ x a))
    (hAZ : ∀ u ∈ A, ∀ v ∈ Z,
      (y u = f ∧ y v = t) ∨ (y v = f ∧ y u = t)) :
    Cuts s d H X Y (box x y l r f t) A Z M := by
  intro U C Q a b u v hc hq ha hb hu hv hp hk
  have hi := hq.trans (Set.preimage_mono hB)
  rcases hXY _ ha _ hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases hAZ _ hu _ hv with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact h.touch hl hs hc hi hq h₁ h₂ h₃ h₄ hp hk
  · exact h.touch hl hs hc hi hq h₁ h₂ h₃ h₄ hp hk.symm
  · exact h.touch hl hs hc hi hq h₁ h₂ h₃ h₄ hp.symm hk
  exact h.touch hl hs hc hi hq h₁ h₂ h₃ h₄ hp.symm hk.symm

end TFIMCKG.Lane
