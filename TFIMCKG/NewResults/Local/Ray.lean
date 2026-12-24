module

public import TFIMCKG.NewResults.Local.Outer
public import TFIMCKG.NewResults.Local.RadialSum

/-!
# A confined odd radial cycle meets every chart arm

Appendix J.9.4, p. 141, L5409. The face potential changes between
the starting site and the outer end of a reaching arm. Each change
along the arm witnesses a physical spatial bond at a definite mesh
time. The choice of this bond uses no rod flags.
-/

public section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w n M : ℕ} [NeZero w] [NeZero n]
    {z : CylinderVertex w n} {A : Set (CylinderVertex w n)}
    {Q : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}

/-- Every reaching arm visits the opposite column or a row next to the cut. -/
theorem ChartArm.exists_not_outerFree (hA : ChartArm z A) :
    ∃ a ∈ A, ¬ OuterFree z a := by
  rcases hA.2.2.2 with h|⟨a,ha,h⟩
  · obtain ⟨a,ha,he⟩ := h (cutColumn z)
    exact ⟨a,ha,fun hf => hf.1 he⟩
  · exact ⟨a,ha,fun hf => h.elim hf.2.2.1 hf.2.2.2⟩

/-- The contact can be chosen at the initial rod of a spatial bond,
even when many copies of the same bond occur at different times. -/
theorem ChartArm.meets_radial_spatial (hA : ChartArm z A) (hw : 2 ≤ w)
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hF : ∀ e, Q e = true → OuterFree z (graphFKSrc cylinderSrc e).1 ∧
      OuterFree z (graphFKDst cylinderDst e).1)
    (hc : seamCharge Q (spatialSeam (radialCut z)) ≠ 0) :
    ∃ b t, Q (.inl (b,t)) = true ∧ cylinderSrc b ∈ A := by
  obtain ⟨f,hf⟩ := exists_gradient_of_outerFree hQ hF
  obtain ⟨r,hr,hout⟩ := hA.exists_not_outerFree
  by_contra hmiss
  have hcol : fkColorCompatible cylinderSrc cylinderDst
      (fun e => decide (cylinderSrc e ∈ A ∧ cylinderDst e ∈ A)) (fun a => decide (f z = f a)) := by
    intro e he
    have h : f (cylinderSrc e) = f (cylinderDst e) := by
      by_contra hne
      obtain ⟨b,t,ht,hb⟩ := exists_time_of_face_ne hf e hne
      exact hmiss ⟨b,t,ht,hb.symm ▸ (of_decide_eq_true he).2⟩
    exact decide_eq_decide.mpr (by rw [h])
  have he := fkIntrinsicConnected_color_eq hcol (hA.2.2.1 r hr)
  have hz : f z = f r := of_decide_eq_true (he.symm.trans (decide_eq_true rfl))
  apply hc
  rw [← flux_spatialParity, flux_radialCut hw z hf, CharTwo.add_eq_zero]
  exact hz.trans (face_eq_of_not_outerFree hf hF hout)

/-- Each prescribed arm meets the projection of an even physical mask
confined to a shell and of odd radial winding. -/
theorem ChartArm.meets_radial (hA : ChartArm z A) (hw : 6 ≤ w) (hn : 6 ≤ n)
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hF : ∀ e, Q e = true → OuterFree z (graphFKSrc cylinderSrc e).1 ∧
      OuterFree z (graphFKDst cylinderDst e).1)
    (hc : seamCharge Q (spatialSeam (radialCut z)) ≠ 0) :
    ∃ e, Q e = true ∧ ((graphFKSrc cylinderSrc e).1 ∈ A ∨ (graphFKDst cylinderDst e).1 ∈ A) := by
  have hside : 2 ≤ min w n := by omega
  obtain ⟨b,t,ht,ha⟩ := hA.meets_radial_spatial (hside.trans (min_le_left w n)) hQ hF hc
  exact ⟨.inl (b,t),ht,Or.inl ha⟩

end TFIMCKG
