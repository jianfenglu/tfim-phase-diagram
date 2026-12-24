module
public import TFIMCKG.CriticalSimonLiebFinite
public import TFIMCKG.CriticalSquareEmbedding
/-! Replace the zeroed ambient interactions in the finite Simon–Lieb bound
by the actual induced graph. This is exact even if many external vertices
and parallel edge labels remain in the zeroed presentation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem fkConnectionProb_inducedEmbedding {V W E F : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (a : V ↪ W) (b : E ↪ F) (s d : E → V) (p q : F → W)
    (j : E → ℝ) (J : F → ℝ)
    (hJ : ∀ e, j e = J (b e))
    (hinc : ∀ e, (a (s e) = p (b e) ∧ a (d e) = q (b e)) ∨
      (a (s e) = q (b e) ∧ a (d e) = p (b e)))
    (hind : ∀ e, e ∈ Set.range b ↔ p e ∈ Set.range a ∧ q e ∈ Set.range a)
    (x y : V) :
    fkConnectionProb p q (simonInsideWeight p q (Set.range a) J) (a x) (a y) =
      fkConnectionProb s d j x y := by
  let v := embeddingComplementEquiv a
  let e := embeddingComplementEquiv b
  let U := {x : W // ¬∃ z : V, a z = x}
  let G := {f : F // ¬∃ z : E, b z = f}
  let : Fintype U := Fintype.ofFinite U
  let : Fintype G := Fintype.ofFinite G
  let P (g : G) := v.symm (p (e (.inr g)))
  let Q (g : G) := v.symm (q (e (.inr g)))
  let src : E ⊕ G → V ⊕ U := Sum.elim (Sum.inl ∘ s) P
  let dst : E ⊕ G → V ⊕ U := Sum.elim (Sum.inl ∘ d) Q
  let I : E ⊕ G → ℝ := Sum.elim j (fun _ => 0)
  let J' := simonInsideWeight p q (Set.range a) J
  have he (f : E ⊕ G) : I f = J' (e f) := by
    cases f with
    | inl f =>
      change j f = simonInsideWeight p q (Set.range a) J (b f)
      have h := (hind (b f)).mp ⟨f,rfl⟩
      simp [simonInsideWeight,h,hJ]
    | inr f =>
      change (0:ℝ) = simonInsideWeight p q (Set.range a) J f.val
      have h : ¬(p f.val ∈ Set.range a ∧ q f.val ∈ Set.range a) := fun ha =>
        f.property ((hind f.val).mpr ha)
      rw [simonInsideWeight,ite_eq_right h]
  have hs (f : E ⊕ G) :
      (v (src f) = p (e f) ∧ v (dst f) = q (e f)) ∨
      (v (src f) = q (e f) ∧ v (dst f) = p (e f)) := by
    cases f with
    | inl f => exact hinc f
    | inr f => exact Or.inl ⟨v.apply_symm_apply _,v.apply_symm_apply _⟩
  exact (fkFreeConnection_iso v e src dst I p q J' he hs (.inl x) (.inl y)).symm.trans
    (fkConnectionProb_isolatedExtension s d j P Q x y).symm

theorem simonOuter_eq_dst {V E : Type*} (s d : E → V) (A : Set V) (e : E) (h : s e∈A) :
    simonOuter s d A e = d e := ite_eq_left h

theorem simonInner_eq_dst {V E : Type*} (s d : E → V) (A : Set V) (e : E) (h : s e∉A) :
    simonInner s d A e = d e := ite_eq_right h

end TFIMCKG
