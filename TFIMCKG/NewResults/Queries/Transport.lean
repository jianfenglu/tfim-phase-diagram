module

public import TFIMCKG.NewResults.Queries.Spatial
public import TFIMCKG.NewResults.Queries.Corners

/-!
# Transport of pinned mesh weights

Appendix L.2.5, pp. 158–159, L5834. When the prescribed rods change,
their temporal factors depend on just one assignment. Reindexing the
interior arrays leaves a common set of free rods and isolates the change
of spatial action as a tilt. The identity uses no division.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N : ℕ} {S B : Finset (Site L)}

/-- The product of the bare temporal factors on the prescribed rods. -/
def meshPinTime (g h : ℝ) (P : Finset ↥S) (z : MeshQuery S B m N) : ℝ :=
  ∏ i ∈ P, meshRodTime g h (z.1.1 i.val) (z.1.2 i.val) (z.2.2 i)

/-- Use the prescribed rods on the pins and the sampled interior rods elsewhere. -/
def meshFrozen (P : Finset ↥S) (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) :
    Site L → MeshRod m N :=
  meshRodAt S B z.2.1 (P.piecewise z.2.2 x)

variable (b : Boundary) (K g h : ℝ)

open scoped Classical in
/-- Unnormalized interior weight restricted to arrays agreeing with the pins. -/
def meshPinnedWeight (P : Finset ↥S) (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) : ℝ :=
  if ∀ i ∈ P, x i = z.2.2 i then meshQueryWeight b K g h S B (z.1, z.2.1, x) else 0

theorem meshPinnedWeight_nonneg (hg : 0 < g) (hh : 0 < h) (P : Finset ↥S)
    (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) :
    0 ≤ meshPinnedWeight b K g h P z x := by
  rw [meshPinnedWeight]
  split
  · exact meshQueryWeight_nonneg b K g h hg hh S B _
  · exact le_rfl

theorem sum_meshPinnedWeight (P : Finset ↥S) (z : MeshQuery S B m N) :
    ∑ x, meshPinnedWeight b K g h P z x = queryMass (meshQueryWeight b K g h S B) P z := by
  rw [queryMass_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [meshPinnedWeight]
  congr 1

theorem meshPinTime_pos (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (P : Finset ↥S) (z : MeshQuery S B m N)
    (hz : 0 < queryMass (meshQueryWeight b K g h S B) P z) :
    0 < meshPinTime g h P z :=
  Finset.prod_pos fun i hi => (meshRodTime_pos_iff g h hg hh _ _ _).mpr
    ((meshQueryMass_pos_iff b K g h hg hh hm hN P z).mp hz i hi)

private theorem meshQueryWeight_piecewise (P : Finset ↥S) (z : MeshQuery S B m N)
    (x w : ↥S → MeshRod m N) (hw : w = P.piecewise z.2.2 x) :
    meshQueryWeight b K g h S B (z.1, z.2.1, w) =
      meshPinTime g h P z * (∏ i ∈ Pᶜ, meshRodTime g h (z.1.1 i.val) (z.1.2 i.val) (x i)) *
        Real.exp (meshRodAction b S K h (meshFrozen P z x)) := by
  rw [hw, meshQueryWeight_product, ← Finset.prod_mul_prod_compl P]
  dsimp only
  refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.piecewise_eq_of_mem _ _ _ hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp hi)]

/-- Change the pins, exterior profile and output spins on the pins. After
cross multiplication by the two pin factors only the spatial tilt remains. -/
theorem meshPinTime_transport (P : Finset ↥S) (z z' : MeshQuery S B m N)
    (he : ∀ i : ↥S, i ∉ P → z.1.1 i.val = z'.1.1 i.val) (hx : z.1.2 = z'.1.2)
    (A C : (↥S → MeshRod m N) → ℝ) (s t : ℝ)
    (hd : ∀ x, meshRodAction b S K h (meshFrozen P z' x) =
      meshRodAction b S K h (meshFrozen P z x) + (s * A x + t * C x)) :
    queryMass (meshQueryWeight b K g h S B) P z' * meshPinTime g h P z =
      meshPinTime g h P z' * tiltedPartition (meshPinnedWeight b K g h P z) A C s t := by
  classical
  let e : Equiv.Perm (↥S → MeshRod m N) := Equiv.piCongrRight fun i =>
    if i ∈ P then Equiv.swap (z.2.2 i) (z'.2.2 i) else Equiv.refl _
  rw [← sum_meshPinnedWeight, ← Equiv.sum_comp e, tiltedPartition_eq_sum,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp : (∀ i ∈ P, e x i = z'.2.2 i) ↔ ∀ i ∈ P, x i = z.2.2 i := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, ite_eq_left hi, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]
  rw [tiltedWeight, meshPinnedWeight, meshPinnedWeight]
  by_cases hpin : ∀ i ∈ P, x i = z.2.2 i
  · have hw : e x = P.piecewise z'.2.2 x := by
      funext i
      by_cases hi : i ∈ P
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hp.mpr hpin i hi]
      · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, ite_eq_right hi, Equiv.refl_apply,
          Finset.piecewise_eq_of_notMem _ _ _ hi]
    have hu : x = P.piecewise z.2.2 x :=
      (P.piecewise_same x).symm.trans (P.piecewise_congr hpin (fun _ _ => rfl))
    have ht : (∏ i ∈ Pᶜ, meshRodTime g h (z.1.1 i.val) (z.1.2 i.val) (x i)) =
        ∏ i ∈ Pᶜ, meshRodTime g h (z'.1.1 i.val) (z'.1.2 i.val) (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [he i (Finset.mem_compl.mp hi), hx]
    rw [ite_eq_left (hp.mpr hpin), ite_eq_left hpin, meshQueryWeight_piecewise b K g h P z' x _ hw,
      meshQueryWeight_piecewise b K g h P z x _ hu, ht, hd, Real.exp_add]
    ac_rfl
  · rw [ite_eq_right (mt hp.mp hpin), ite_eq_right hpin, zero_mul, zero_mul, mul_zero]

end TFIMCKG
