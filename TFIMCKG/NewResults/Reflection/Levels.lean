module

public import TFIMCKG.NewResults.Reflection.Walk

/-!
# Matching vertical levels by conservation of parity

Appendix J.3.2, L4996–5001. Work on the original grid. The parity of
the upward bonds of one color is unchanged when moving past a row,
provided the colors match on the intervening vertical steps and are
constant on every occupied horizontal segment of the new row.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {Q : CylinderShape w h M}

def levelFlux (Q : CylinderShape w h M) (j : Fin h) (f : CylinderVertex w h → ZMod 2) :=
  ∑ v, spatialParity Q (.inr v) * (if v.2 = j then f v else 0)

theorem levelFlux_congr (j : Fin h) {f g : CylinderVertex w h → ZMod 2}
    (he : ∀ v : CylinderVertex w h, v.2 = j → usesColumnBond Q v → f v = g v) :
    levelFlux Q j f = levelFlux Q j g := by
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hn : spatialParity Q (.inr v) = 0
  · rw [hn,zero_mul,zero_mul]
  by_cases hj : v.2 = j
  · rw [he v hj (exists_time_of_spatialParity_ne_zero hn)]
  simp [hj]

theorem levelFlux_rotate (hQ : binaryIncidence (graphFKSrc cylinderSrc)
    (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (j : Fin h) {f g : CylinderVertex w h → ZMod 2}
    (hx : ∀ v : CylinderVertex w h, v.2 = finRotate h j → usesRowBond Q v →
      g v = g ((rectangle w h).X v))
    (hy : ∀ v : CylinderVertex w h, v.2 = j → usesColumnBond Q v →
      f v = g ((rectangle w h).Y v)) :
    levelFlux Q j f = levelFlux Q (finRotate h j) g := by
  let G := rectangle w h
  let F (v : CylinderVertex w h) := if v.2 = finRotate h j then g v else 0
  have hi : binaryIncidence src G.dst (spatialParity Q) = 0 := by
    rw [rectangle_dst]
    change binaryIncidence cylinderSrc cylinderDst (spatialParity Q) = 0
    rw [binaryIncidence_spatialParity,hQ,map_zero]
  have he := ((G.flat_dual_iff _).mpr hi).cup_gradient_right F
  rw [G.cup_dual,Fintype.sum_sum_type] at he
  have hh : (∑ v, spatialParity Q (.inl v) * G.gradient F (.inl v)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hn : spatialParity Q (.inl v) = 0
    · rw [hn,zero_mul]
    change _ * (F v + F (G.X v)) = 0
    have hs : F v = F (G.X v) := by
      have hy' : (G.X v).2 = v.2 := rfl
      simp only [F,hy']
      split
      next hv => exact hx _ hv (exists_time_of_spatialParity_ne_zero hn)
      rfl
    rw [hs,ZModModule.add_self,mul_zero]
  rw [hh,zero_add] at he
  apply sub_eq_zero.mp
  rw [ZModModule.sub_eq_add,add_comm,levelFlux,levelFlux,← Finset.sum_add_distrib]
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hn : spatialParity Q (.inr v) = 0
  · rw [hn,zero_mul,zero_mul,zero_mul,zero_add]
  change _ + _ = _ * (F v + F (G.Y v))
  have hv : F (G.Y v) = if v.2 = j then f v else 0 := by
    change (if finRotate h v.2 = finRotate h j then _ else _) = _
    simp only [Equiv.apply_eq_iff_eq]
    split
    next hj => exact (hy _ hj (exists_time_of_spatialParity_ne_zero hn)).symm
    rfl
  rw [hv,mul_add]

theorem levelFlux_last [NeZero h] (Q : CylinderShape w h M) :
    levelFlux Q (-1) (fun _ => 1) = seamCharge Q (transverseSwap w h M) := by
  rw [← spatialSeam_rectangleP,← flux_spatialParity,flux,Fintype.sum_sum_type]
  simp only [rectangleP,binaryBit_false,mul_zero,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases ht : wrap v.2
  · have hv : v.2 ≠ -1 := fun he => Bool.false_ne_true (ht.symm.trans
      ((wrap_eq_true_iff _).mpr he))
    simp [hv]
  · simp [(wrap_eq_true_iff _).mp ht]

theorem levelFlux_one [NeZero w] [NeZero h] (hQ : binaryIncidence (graphFKSrc cylinderSrc)
    (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0) (j : Fin h) :
    levelFlux Q j (fun _ => 1) = seamCharge Q (transverseSwap w h M) := by
  rw [← levelFlux_last]
  let f (v : CylinderVertex w h) := levelFlux Q v.2 (fun _ => 1)
  exact eq_of_steps (rectangle w h) f (fun _ => rfl) (fun v =>
    (levelFlux_rotate hQ v.2 (f := fun _ => 1) (g := fun _ => 1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)).symm) (0,j) (0,-1)

end TFIMCKG
