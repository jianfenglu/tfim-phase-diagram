module

public import TFIMCKG.NewResults.Mask.Compatible

/-!
# Separating a twist from the rest of a cut

Appendix I.3.3, pp. 111–112, L4634. Split a cut into disjoint parts
`p` and `q`. Delete all edges of the cut. If the twist on `p` is
inconsistent, some remaining cluster joins the true-side endpoints of
an open edge of `p` and an open edge of `q`.
-/

public section
namespace TFIMCKG
open scoped Classical

/-- On a cut edge, only the cluster color on the true side matters.
Off the cut the two cluster colors agree. -/
private theorem twist_edge_of_split_cut :
    ∀ x y u v p q : Bool, (x ^^ y) = (p ^^ q) →
      (p = true → q = false ∧ (if x then u else v) = true) →
      (q = true → (if x then u else v) = false) →
      (p = false → q = false → u = v) →
      (x && u) = ((y && v) ^^ p) := by decide

variable {V E : Type} (s d : E → V)

/-- Inconsistency forces a connection avoiding both parts of the cut.
Selecting the true side fixes just one endpoint for each edge. -/
theorem exists_fkIntrinsicConnected_of_not_fkTwistCompatible
    (p q : E → Bool) (disj : ∀ e, p e = true → q e = false)
    (a : V → Bool) (cut : ∀ e, (a (s e) ^^ a (d e)) = (p e ^^ q e))
    (ω : E → Bool) (h : ¬ ∃ x, fkTwistCompatible s d p ω x) :
    ∃ e, p e = true ∧ ∃ f, q f = true ∧
      (fkIntrinsicConnected s d (fun i => if p i || q i then false else ω i)
        (if a (s e) then s e else d e) (if a (s f) then s f else d f) ∧
        ω e = true) ∧ ω f = true := by
  let b (e : E) := if a (s e) then s e else d e
  let η (e : E) := if p e || q e then false else ω e
  let R (z : V) := ∃ e, p e = true ∧ ω e = true ∧ fkIntrinsicConnected s d η (b e) z
  let C (z : V) := decide (R z)
  have hC (z : V) : C z = true ↔ R z := decide_eq_true_iff
  have step {x y : V} (hxy : fkIntrinsicConnected s d η x y) : R x → R y := by
    rintro ⟨e, hp, he, hx⟩
    exact ⟨e, hp, he, Relation.EqvGen.trans _ _ _ hx hxy⟩
  by_contra hsep
  apply h
  refine ⟨fun z => a z && C z, fun e he => ?_⟩
  apply twist_edge_of_split_cut _ _ _ _ _ _ (cut e)
  · intro hp
    refine ⟨disj e hp, ?_⟩
    rw [← apply_ite C]
    exact (hC (b e)).mpr ⟨e, hp, he, Relation.EqvGen.refl _⟩
  · intro hq
    rw [← apply_ite C]
    apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨i, hp, hi, hconn⟩ := (hC (b e)).mp htrue
    exact hsep ⟨i, hp, e, hq, ⟨hconn, hi⟩, he⟩
  · intro hp hq
    have hη : η e = true := by simp [η, hp, hq, he]
    have hsd : fkIntrinsicConnected s d η (s e) (d e) :=
      Relation.EqvGen.rel _ _ ⟨e, hη, rfl, rfl⟩
    exact Bool.eq_iff_iff.mpr ((hC _).trans
      ((Iff.intro (step hsd) (step (Relation.EqvGen.symm _ _ hsd))).trans (hC _).symm))

end TFIMCKG
