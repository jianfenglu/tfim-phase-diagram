module

public import TFIMCKG.NewResults.Tile.Axis

/-!
# Free plus-shaped tile on the square mesh

Appendix J.6.1, pp. 129–130, L5167–5180 and J.8.1, pp. 134–135,
L5283. Retain a spatial bond exactly when it is a free-square bond
with both ends in the plus. All rods have full time circles. The rods
outside the plus have no spatial interactions and contribute independent
factors to both parts of a normalized tile correlation.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable (a b M : ℕ)

/-- Either spatial coordinate lies in the central interval. -/
def plusSite (v : CylinderVertex (a+b+a) (a+b+a)) : Prop :=
  (a ≤ v.1.val ∧ v.1.val < a + b) ∨ (a ≤ v.2.val ∧ v.2.val < a + b)

theorem plusSite_reflect (v : CylinderVertex (a+b+a) (a+b+a)) :
    plusSite a b (plusReflectSite a b v) ↔ plusSite a b v := by
  simp only [plusSite, plusReflectSite_apply, Fin.val_rev]
  omega

/-- Spatial interactions of the free tile, with zero coefficients
on deleted edges of the ambient square. -/
def plusSpatialCoupling (K : ℝ) (e : CylinderEdge (a+b+a) (a+b+a)) : ℝ :=
  if plusSite a b (cylinderSrc e) ∧ plusSite a b (cylinderDst e)
  then cylinderCoupling K 0 0 e else 0

/-- The corresponding Trotter interactions, with `M + 1` time levels. -/
def plusTileCoupling (K g : ℝ) :
    GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M → ℝ :=
  graphFKCoupling M (plusSpatialCoupling a b K) g

theorem plusSpatialCoupling_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ plusSpatialCoupling a b K :=
  fun e => ite_nonneg (cylinderCoupling_nonneg hK le_rfl le_rfl e) le_rfl

theorem plusTileCoupling_nonneg {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) :
    0 ≤ plusTileCoupling a b M K g :=
  graphFKCoupling_nonneg M _ g hg (plusSpatialCoupling_nonneg a b hK)

private theorem axialCoupling_rev_finRotate {n : ℕ} (K : ℝ) (i : Fin n) :
    axialCoupling K 0 (finRotate n i).rev = axialCoupling K 0 i := by
  have h : (finRotate n i).rev.val + 1 = n ↔ i.val + 1 = n := by
    rw [Fin.val_rev, finRotate_val_eq_mod]
    by_cases hi : i.val + 1 = n
    · rw [hi, Nat.mod_self]
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [axialCoupling, h]

theorem plusSpatialCoupling_reflect (K : ℝ) (e : CylinderEdge (a+b+a) (a+b+a)) :
    plusSpatialCoupling a b K (plusReflectSpatialEdge a b e) = plusSpatialCoupling a b K e := by
  have he : cylinderCoupling K 0 0 (plusReflectSpatialEdge a b e) = cylinderCoupling K 0 0 e := by
    rcases e with ⟨i, j⟩ | ⟨i, j⟩
    · exact axialCoupling_rev_finRotate K i
    · exact axialCoupling_rev_finRotate K j
  simp only [plusSpatialCoupling, plusReflectSpatialEdge_src, plusReflectSpatialEdge_dst,
    plusSite_reflect, he, and_comm]

theorem plusTileCoupling_reflect (K g : ℝ)
    (e : GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M) :
    plusTileCoupling a b M K g (plusReflectEdge a b M e) = plusTileCoupling a b M K g e := by
  rcases e with ⟨e, t⟩ | z
  · exact congrArg (· / (↑(M + 1 : ℕ) : ℝ)) (plusSpatialCoupling_reflect a b K e)
  · rfl

/-- An active spatial edge increases the coordinate sum by exactly one.
In particular the free wrap labels cannot give a step across the axis. -/
theorem plusSpatialCoupling_step (K : ℝ) (e : CylinderEdge (a+b+a) (a+b+a))
    (he : plusSpatialCoupling a b K e ≠ 0) :
    (cylinderDst e).1.val + (cylinderDst e).2.val =
      (cylinderSrc e).1.val + (cylinderSrc e).2.val + 1 := by
  have hc : cylinderCoupling K 0 0 e ≠ 0 := by
    intro hz
    exact he (by simp only [plusSpatialCoupling, hz, ite_self])
  have ht (i : Fin (a+b+a)) (h : axialCoupling K 0 i ≠ 0) :
      (finRotate (a+b+a) i).val = i.val + 1 := by
    rw [finRotate_val_eq_mod]
    apply Nat.mod_eq_of_lt
    by_contra! hi
    exact h (ite_eq_left (by omega))
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · change (finRotate (a+b+a) i).val + j.val = i.val + j.val + 1
    rw [ht i hc, add_right_comm]
  · change i.val + (finRotate (a+b+a) j).val = i.val + j.val + 1
    rw [ht j hc, add_assoc i.val j.val 1]

private theorem plus_closed_half (v w : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M)
    (h : w.1.1.val + w.1.2.val = v.1.1.val + v.1.2.val ∨
      w.1.1.val + w.1.2.val = v.1.1.val + v.1.2.val + 1) :
    (¬ plusFar a b M v ∧ ¬ plusFar a b M w) ∨
    (¬ plusFar a b M (plusReflect a b M v) ∧ ¬ plusFar a b M (plusReflect a b M w)) := by
  simp only [plusFar, plusReflect_apply, Fin.val_rev]
  omega

/-- Each nonzero interaction lies in a closed half of the square.
The assertion includes the temporal bonds of the isolated rods. -/
theorem plusReflect_side (K g : ℝ)
    (e : GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M)
    (he : plusTileCoupling a b M K g e ≠ 0) :
    (¬ plusFar a b M (graphFKSrc cylinderSrc e) ∧ ¬ plusFar a b M (graphFKDst cylinderDst e)) ∨
    (¬ plusFar a b M (plusReflect a b M (graphFKSrc cylinderSrc e)) ∧
      ¬ plusFar a b M (plusReflect a b M (graphFKDst cylinderDst e))) := by
  apply plus_closed_half
  rcases e with ⟨e, t⟩ | z
  · exact Or.inr (plusSpatialCoupling_step a b K e (fun h =>
      he (by simp only [plusTileCoupling, graphFKCoupling, h, zero_div])))
  · exact Or.inl rfl

end TFIMCKG
