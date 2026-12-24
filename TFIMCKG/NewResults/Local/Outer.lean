module

public import TFIMCKG.NewResults.Local.Radial
public import TFIMCKG.NewResults.Lift.PeriodGrid

/-!
# Outer face potential of a confined mesh cycle

Appendix J.9.4, p. 141, L5404–5409. A vacant row and column remove
the two torus periods. A face potential then exists on the whole torus.
It can change along a dual edge only if a physical spatial edge leaves
the rod indexed by the terminal face.
-/

public section
namespace TFIMCKG.SpatialGrid

variable {w n M : ℕ}
    {Q : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
    {f : CylinderVertex w n → ZMod 2}

/-- Changing the potential across a dual edge requires at least one
occupied time copy of the crossed spatial bond. -/
theorem exists_time_of_face_ne
    (hf : spatialParity Q ∘ (rectangle w n).dualEdge = (rectangle w n).gradient f)
    (e : CylinderEdge w n) (hne : f (cylinderSrc e) ≠ f (cylinderDst e)) :
    ∃ b t, Q (.inl (b,t)) = true ∧ cylinderSrc b = cylinderDst e := by
  have h : spatialParity Q ((rectangle w n).dualEdge e) ≠ 0 := by
    rw [show spatialParity Q ((rectangle w n).dualEdge e) =
      (rectangle w n).gradient f e from congrFun hf e, gradient,
      rectangle_dst, Ne, CharTwo.add_eq_zero]
    exact hne
  obtain ⟨t,ht⟩ := exists_time_of_spatialParity_ne_zero h
  exact ⟨_,t,ht,by cases e <;> rfl⟩

variable [NeZero w] [NeZero n] {z : CylinderVertex w n}

/-- Confinement makes the horizontal seam a coboundary, by exchanging
the axes in the chart potential. -/
private theorem horizontal_compatible
    (hF : ∀ e, Q e = true → OuterFree z (graphFKSrc cylinderSrc e).1 ∧
      OuterFree z (graphFKDst cylinderDst e).1) :
    fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (horizontalSwap w n M) Q (fun v => chartPotential (z.2,z.1) (v.1.2,v.1.1)) := by
  intro e he
  have hs := (hF e he).1.1
  have hd := (hF e he).2.1
  rcases e with ⟨⟨i,j⟩ | r,t⟩ | v
  · exact chartPotential_edge (M := M) (z.2,z.1) (.inl (.inr (j,i),t)) ⟨hs,hd⟩
  · exact (Bool.xor_false _).symm
  · exact (Bool.xor_false _).symm

/-- Project a confined physical cycle to a boundary of a binary face
function. No connectedness of the physical cycle is needed. -/
theorem exists_gradient_of_outerFree
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hF : ∀ e, Q e = true → OuterFree z (graphFKSrc cylinderSrc e).1 ∧
      OuterFree z (graphFKDst cylinderDst e).1) :
    ∃ f, spatialParity Q ∘ (rectangle w n).dualEdge = (rectangle w n).gradient f := by
  have ht : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w n M) Q (fun v => chartPotential z v.1) := by
    intro e he
    exact chartPotential_edge z e ⟨(hF e he).1.2.1,(hF e he).2.2.1⟩
  have hp : flux (spatialParity Q) rectangleP = 0 := by
    rw [flux_spatialParity, spatialSeam_rectangleP]
    exact (fkTwistCompatible_iff_cycle _ _ Q _).mp ⟨_,ht⟩ Q hQ le_rfl
  have hq : flux (spatialParity Q) rectangleQ = 0 := by
    rw [flux_spatialParity, spatialSeam_rectangleQ]
    exact (fkTwistCompatible_iff_cycle _ _ Q _).mp ⟨_,horizontal_compatible hF⟩ Q hQ le_rfl
  have hD : binaryIncidence src (rectangle w n).dst (spatialParity Q) = 0 := by
    rw [rectangle_dst, binaryIncidence_spatialParity]
    change binaryFiberSum Prod.fst
      (binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q)) = 0
    rw [hQ, map_zero]
  obtain ⟨g,hg⟩ := (rectangle_periods w n).exists_gradient
    (((rectangle w n).flat_dual_iff _).mpr hD)
  have hp' := ((rectangle w n).cup_dual (spatialParity Q) (binaryBit ∘ rectangleP)).trans hp
  have hq' := ((rectangle w n).cup_dual (spatialParity Q) (binaryBit ∘ rectangleQ)).trans hq
  rw [hp', hq', zero_smul, zero_smul, add_zero, add_zero] at hg
  exact ⟨g,hg⟩

/-- All permitted exits of a chart arm have the same face value.
A vacant row connects to the vacant column at their intersection. -/
theorem face_eq_of_not_outerFree
    (hf : spatialParity Q ∘ (rectangle w n).dualEdge = (rectangle w n).gradient f)
    (hF : ∀ e, Q e = true → OuterFree z (graphFKSrc cylinderSrc e).1 ∧
      OuterFree z (graphFKDst cylinderDst e).1)
    {r : CylinderVertex w n} (hr : ¬ OuterFree z r) :
    f r = f (cutColumn z,z.2) := by
  have step (e : CylinderEdge w n) (he : ¬ OuterFree z (cylinderDst e)) :
      f (cylinderDst e) = f (cylinderSrc e) := by
    by_contra hne
    obtain ⟨b,t,ht,hb⟩ := exists_time_of_face_ne hf e (Ne.symm hne)
    apply he
    rw [← hb]
    exact (hF (.inl (b,t)) ht).1
  obtain ⟨i,j⟩ := r
  have hc : f (cutColumn z,j) = f (cutColumn z,z.2) :=
    (rectangle w n).connected (fun a => f (cutColumn z,a.2)) (fun _ => rfl)
      (fun a => step (.inr (cutColumn z,a.2)) (fun h => h.1 rfl)) (i,j) z
  by_cases hi : i = cutColumn z
  · rw [hi]; exact hc
  have hrow (x : Fin w) : ¬ OuterFree z (x,j) := fun h => hr ⟨hi,h.2⟩
  exact Eq.trans ((rectangle w n).connected (fun a => f (a.1,j))
    (fun a => step (.inl (a.1,j)) (hrow _)) (fun _ => rfl) (i,j) (cutColumn z,j)) hc

end TFIMCKG.SpatialGrid
