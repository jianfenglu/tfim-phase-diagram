module
public import TFIMCKG.OrderedAnnulusNestedExposure

/-! Every path from outside to inside has an actual first incoming
bond; the prefix connecting it to the old cluster is measurable
from the old region. No wired path is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*}

def orderedAnnulusRegionMask (s d : E → V) (R : V → Prop) (a : E → Bool) (e : E) : Bool :=
  a e && decide (R (s e) ∧ R (d e))

theorem orderedFKIntrinsic_first_crossing (s d : E → V) (R : V → Prop) (a : E → Bool) {x y : V}
    (hx : R x) (hy : ¬R y) (h : fkIntrinsicConnected s d a x y) :
    ∃ e u v, a e = true ∧ R u ∧ ¬R v ∧
      ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) ∧
      fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x u := by
  let rel (u v : V) := ∃ e, a e = true ∧ s e = u ∧ d e = v
  let P := ∃ e u v, a e = true ∧ R u ∧ ¬R v ∧
    ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) ∧
    fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x u
  have h' : Relation.ReflTransGen (Relation.SymmGen rel) x y := by
    rw [Relation.EqvGen.reflTransGen_symmGen]
    exact h
  have aux {z : V} (q : Relation.ReflTransGen (Relation.SymmGen rel) x z) :
      (R z ∧ fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x z) ∨ P := by
    induction q with
    | refl => exact Or.inl ⟨hx,Relation.EqvGen.refl _⟩
    | @tail u v q he ih =>
      rcases ih with ⟨hu,hPath⟩|hDone
      · have hW : ∃ e, a e=true ∧ ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) := by
          rcases he with he|he
          · obtain ⟨e,ha,hs,hd⟩ := he
            exact ⟨e,ha,Or.inl ⟨hs,hd⟩⟩
          · obtain ⟨e,ha,hs,hd⟩ := he
            exact ⟨e,ha,Or.inr ⟨hd,hs⟩⟩
        obtain ⟨e,he,hDir⟩ := hW
        by_cases hv : R v
        · apply Or.inl
          refine ⟨hv,Relation.EqvGen.trans _ _ _ hPath ?_⟩
          rcases hDir with ⟨hs,hd⟩|⟨hd,hs⟩
          · exact Relation.EqvGen.rel _ _ ⟨e,by simp [orderedAnnulusRegionMask,he,hs,hd,hu,hv],hs,hd⟩
          · exact Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _ ⟨e,by simp [orderedAnnulusRegionMask,he,hs,hd,hu,hv],hs,hd⟩)
        · exact Or.inr ⟨e,u,v,he,hu,hv,hDir,hPath⟩
      · exact Or.inr hDone
  rcases aux h' with hA|hB
  · exact (hy hA.1).elim
  · exact hB

theorem orderedAnnulusIntrinsic_first_radius_crossing
    (s d : E → V) (r : V → ℕ)
    (hAdj : ∀ e, r (s e) ≤ r (d e)+1 ∧ r (d e) ≤ r (s e)+1)
    (j : ℕ) (a : E → Bool) {x y : V} (hx : j ≤ r x) (hy : r y < j)
    (h : fkIntrinsicConnected s d a x y) :
    ∃ e u v, a e = true ∧ r u = j ∧ r v+1=j ∧
      ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) ∧
      fkIntrinsicConnected s d (orderedAnnulusRegionMask s d (fun v => j ≤ r v) a) x u := by
  obtain ⟨e,u,v,he,hu,hv,hDir,hP⟩ := orderedFKIntrinsic_first_crossing s d
    (fun w => j ≤ r w) a hx (by omega) h
  have hNear := hAdj e
  have hUV : r u ≤ r v+1 := by
    rcases hDir with ⟨hs,hd⟩|⟨hd,hs⟩
    · rw [hs,hd] at hNear
      exact hNear.1
    · rw [hs,hd] at hNear
      exact hNear.2
  exact ⟨e,u,v,he,by omega,by omega,hDir,hP⟩

end TFIMCKG
