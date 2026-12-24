module

public import TFIMCKG.NewResults.Lift.Chart

/-!
# Reaching arms from the first graph

Appendix J.10.2, p. 144, L5488. Project the component of a root after
removing edges at the cut. The projection is spatially connected.
If no projected vertex is adjacent to the cut then the entire original
component was retained, so the projection must span the width.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- An edge mask retaining every edge incident to its root component
retains that whole component in the original graph. -/
private theorem connected_of_retained {V E : Type} {s d : E → V} {P C : E → Bool} {u v : V}
    (h : ∀ e, P e = true →
      (fkIntrinsicConnected s d C u (s e) ∨ fkIntrinsicConnected s d C u (d e)) → C e = true)
    (hv : oddPart s d P v = oddPart s d P u) : fkIntrinsicConnected s d C u v := by
  let R := fkIntrinsicConnected s d C u
  have hc : fkColorCompatible s d P (fun a => decide (R a)) := by
    intro e he
    apply decide_eq_decide.mpr
    constructor
    · intro hs
      exact Relation.EqvGen.trans _ _ _ hs
        (Relation.EqvGen.rel _ _ ⟨e,h e he (Or.inl hs),rfl,rfl⟩)
    · intro hd
      exact Relation.EqvGen.trans _ _ _ hd (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨e,h e he (Or.inr hd),rfl,rfl⟩))
  have he := fkIntrinsicConnected_color_eq hc (Quotient.exact hv)
  exact of_decide_eq_true (he.trans (decide_eq_true (show R u from Relation.EqvGen.refl _)))

/-- Forget times along a path. A temporal edge becomes an equality,
and each spatial step uses two vertices of the projected component. -/
private theorem connected_projection {R E : Type} {M : ℕ} (s d : E → R)
    (C : GraphFKEdge R E M → Bool) (A : Set R) {u v : GraphFKVertex R M}
    (ha : ∀ y, fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) C u y → y.1 ∈ A)
    (hv : fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) C u v) :
    fkIntrinsicConnected s d (fun e => decide (s e ∈ A ∧ d e ∈ A)) u.1 v.1 := by
  let F (a b : GraphFKVertex R M) :=
    ∃ e, C e = true ∧ graphFKSrc s e = a ∧ graphFKDst d e = b
  have path : Relation.ReflTransGen (Relation.SymmGen F) u v := by
    rw [Relation.EqvGen.reflTransGen_symmGen]
    exact hv
  have mem (y) (hy : Relation.ReflTransGen (Relation.SymmGen F) u y) : y.1 ∈ A := by
    rw [Relation.EqvGen.reflTransGen_symmGen] at hy
    exact ha y hy
  have step (a b) (hab : F a b) (ha' : a.1 ∈ A) (hb' : b.1 ∈ A) :
      fkIntrinsicConnected s d (fun e => decide (s e ∈ A ∧ d e ∈ A)) a.1 b.1 := by
    obtain ⟨e,_,rfl,rfl⟩ := hab
    rcases e with ⟨e,t⟩ | y
    · exact Relation.EqvGen.rel _ _ ⟨e,decide_eq_true ⟨ha',hb'⟩,rfl,rfl⟩
    · exact Relation.EqvGen.refl _
  clear hv
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | @tail a b path' edge ih =>
    have ha' := mem a path'
    have hb' := mem b (path'.tail edge)
    refine Relation.EqvGen.trans _ _ _ ih ?_
    exact edge.elim (fun e => step a b e ha' hb')
      (fun e => Relation.EqvGen.symm _ _ (step b a e hb' ha'))

variable {w n M : ℕ} [NeZero n]

/-- The spatial sites reached from `u` by open edges of `P` inside the chart. -/
@[expose] def chartProjection (z : CylinderVertex w n)
    (P : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool)
    (u : GraphFKVertex (CylinderVertex w n) M) : Set (CylinderVertex w n) :=
  {a | ∃ t, fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (fun e => P e && decide (InChart z e)) u (a,t)}

/-- Only a level adjacent to the cut can lead out of the chart. -/
private theorem inChart_of_not_adjacent {z : CylinderVertex w n} {A : Set (CylinderVertex w n)}
    (ha : ∀ a ∈ A, a.2 ≠ cutLevel z)
    (hn : ¬ ∃ a ∈ A, finRotate n a.2 = cutLevel z ∨ finRotate n (cutLevel z) = a.2)
    (e : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M)
    (he : (graphFKSrc cylinderSrc e).1 ∈ A ∨ (graphFKDst cylinderDst e).1 ∈ A) : InChart z e := by
  rcases e with ⟨r | ⟨i,j⟩,t⟩ | y
  · have h : r.2 ≠ cutLevel z := he.elim (ha _) (ha _)
    exact ⟨h,h⟩
  · rcases he with hs|hd
    · exact ⟨ha _ hs,fun h => hn ⟨_,hs,Or.inl h⟩⟩
    · exact ⟨fun h => hn ⟨_,hd,Or.inr (congrArg (finRotate n) h.symm)⟩,ha _ hd⟩
  · have h := ha y.1 (he.elim id id)
    exact ⟨h,h⟩

variable {P : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
  {z : CylinderVertex w n} {u : GraphFKVertex (CylinderVertex w n) M}

/-- The component projection is chosen using only the first graph. -/
theorem SpansLevel.chartArm (hu : SpansLevel P u) (hn : 2 ≤ n) (hz : u.1 = z) :
    ChartArm z (chartProjection z P u) := by
  let C := fun e => P e && decide (InChart z e)
  let A := chartProjection z P u
  have mem (v) (hv : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) C u v) :
      v.1 ∈ A := ⟨v.2,hv⟩
  have hu' : u.1.2 ≠ cutLevel z := by rw [hz]; exact ne_cutLevel hn z
  have ha : ∀ a ∈ A, a.2 ≠ cutLevel z := by
    rintro a ⟨t,ht⟩
    have hc : fkColorCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) C
        (fun v => decide (v.1.2 ≠ cutLevel z)) := by
      intro e he
      have h : InChart z e := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
      exact (decide_eq_true h.1).trans (decide_eq_true h.2).symm
    exact of_decide_eq_true ((fkIntrinsicConnected_color_eq hc ht).symm.trans (decide_eq_true hu'))
  change ChartArm z A
  refine ⟨hz ▸ mem u (Relation.EqvGen.refl _),ha,?_,?_⟩
  · rintro a ⟨t,ht⟩
    exact hz ▸ connected_projection cylinderSrc cylinderDst C A mem ht
  · by_cases hit : ∃ a ∈ A, finRotate n a.2 = cutLevel z ∨ finRotate n (cutLevel z) = a.2
    · exact Or.inr hit
    have keep (v) (hv : oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P v =
        oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u) : v.1 ∈ A := by
      refine mem v (connected_of_retained ?_ hv)
      intro e he he'
      exact Bool.and_eq_true_iff.mpr ⟨he,decide_eq_true
        (inChart_of_not_adjacent ha hit e (he'.imp (mem _) (mem _)))⟩
    left
    rcases hu with hu|hu
    · intro i
      obtain ⟨v,hi,hv⟩ := hu i
      exact ⟨v.1,keep v hv,hi⟩
    · obtain ⟨v,hi,hv⟩ := hu (cutLevel z)
      exact (ha v.1 (keep v hv) hi).elim

end TFIMCKG
