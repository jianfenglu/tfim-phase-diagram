module

public import TFIMCKG.NewResults.Lane.Clip
public import TFIMCKG.NewResults.Glue.Bound
public import TFIMCKG.OrderedPlanarCrossingFlux

/-!
# Passages in spatial sets

Appendix J.8.4, L5341–5347. The sets specify rods. The paths between
them and all their restrictions are still in the physical mesh. Each
subregion uses the induced bond mask, with vertical clocks preserved.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R)
  (U : GraphFKEdge R E M → Bool) (H X Y : Set R)

/-- One physical path with endpoints on prescribed faces. -/
def Pass : Prop :=
  ∃ a b, a.1 ∈ X ∧ b.1 ∈ Y ∧
    Via (graphFKSrc s) (graphFKDst d) U (Prod.fst ⁻¹' H) a b

/-- Every set of fewer than n rods misses an entire passage. -/
def Many (n : ℕ) : Prop :=
  ∀ F : Finset R, F.card < n → Pass s d U (H \ ↑F) X Y

/-- A chart unwraps all bonds with both ends in H. -/
structure Grid (x y : R → ℕ) : Prop where
  inj : ∀ a ∈ H, ∀ b ∈ H, x a = x b → y a = y b → a = b
  step : ∀ e, s e ∈ H → d e ∈ H →
    (x (s e),y (s e)) = (x (d e),y (d e)) ∨
    orderedSquareGridAdjacent (x (s e),y (s e)) (x (d e),y (d e))

def mask (M : ℕ) : GraphFKEdge R E M → Bool :=
  fun e => decide ((graphFKSrc s e).1 ∈ H ∧ (graphFKDst d e).1 ∈ H)

variable {s d H X Y U} {W : GraphFKEdge R E M → Bool} {x y : R → ℕ}
  {H' X' Y' : Set R} {n : ℕ}

theorem Pass.flip (h : Pass s d U H X Y) : Pass s d U H Y X := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  exact ⟨b,a,hb,ha,hp.symm⟩

theorem Pass.mono (h : Pass s d U H X Y) (hH : H ⊆ H') (hx : X ⊆ X') (hy : Y ⊆ Y') :
    Pass s d U H' X' Y' := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  exact ⟨a,b,hx ha,hy hb,hp.mono (Set.preimage_mono hH)⟩

theorem Many.flip (h : Many s d U H X Y n) : Many s d U H Y X n :=
  fun F hF => (h F hF).flip

theorem Many.pass (h : Many s d U H X Y n) (hn : 1 ≤ n) : Pass s d U H X Y :=
  (h ∅ (by simpa)).mono Set.sdiff_subset Set.Subset.rfl Set.Subset.rfl

theorem Grid.swap (h : Grid s d H x y) : Grid s d H y x := by
  refine ⟨fun a ha b hb h₁ h₂ => h.inj a ha b hb h₂ h₁,?_⟩
  intro e hs hd
  rcases h.step e hs hd with he|he
  · exact Or.inl (congrArg Prod.swap he)
  exact Or.inr he.symm

theorem Grid.mono (h : Grid s d H x y) (hs : H' ⊆ H) : Grid s d H' x y :=
  ⟨fun a ha b hb => h.inj a (hs ha) b (hs hb),fun e ha hb => h.step e (hs ha) (hs hb)⟩

theorem Grid.mesh (h : Grid s d H x y) (e : GraphFKEdge R E M)
    (hs : (graphFKSrc s e).1 ∈ H) (hd : (graphFKDst d e).1 ∈ H) :
    let a := (graphFKSrc s e).1
    let b := (graphFKDst d e).1
    (x a,y a) = (x b,y b) ∨ orderedSquareGridAdjacent (x a,y a) (x b,y b) := by
  rcases e with ⟨e,t⟩|v
  · exact h.step e hs hd
  exact Or.inl rfl

theorem Grid.unit (h : Grid s d H x y) (M : ℕ) :
    UnitSteps (graphFKSrc (M := M) s) (graphFKDst d) (Prod.fst ⁻¹' H) (x ∘ Prod.fst) := by
  intro e hs hd
  rcases h.mesh e hs hd with he | ⟨_,h₁|h₁⟩ | ⟨h₁,_⟩
  · simp only [Prod.mk.injEq] at he
    simp only [Function.comp_apply,he.1,le_add_iff_nonneg_right,Nat.zero_le,and_self]
  all_goals
    simp only [Function.comp_apply] at *
    omega

theorem mask_internal (s d : E → R) (H : Set R) (M : ℕ) :
    Internal (graphFKSrc s) (graphFKDst d) (mask s d H M) (Prod.fst ⁻¹' H) :=
  fun _ he => of_decide_eq_true he

theorem Pass.port (h : Pass s d U H X Y) :
    PortConnection (graphFKSrc s) (graphFKDst d) (Prod.fst ⁻¹' (H ∩ X))
      (Prod.fst ⁻¹' (H ∩ Y)) (U ⊓ mask s d H M) := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  exact ⟨a,⟨hp.left,ha⟩,b,⟨hp.right,hb⟩,hp.path⟩

end TFIMCKG.Lane
