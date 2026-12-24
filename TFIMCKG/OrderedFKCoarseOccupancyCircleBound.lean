module
public import TFIMCKG.OrderedFKCoarseOccupancyMeshBound
public import TFIMCKG.OrderedFKDyadicPhysicalCylinderLimit

/-! Uniform true finite-volume marked FK probability of an occupied
dyadic cell. The death category is an occupancy, not the monotone
vacancy bit used in the dyadic encoding. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)] [Nonempty V]

def orderedFKDyadicOccupancyTest (d b : Bool) : ℝ :=
  if b=!d then 1 else 0

theorem orderedFKDyadicOccupancyTest_mesh (M : ℕ) (w : GraphFKEdge V E M→Bool)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1) (orderedFKMeshDyadicCode M w z)=
      if orderedFKMeshDyadicOccupies M w z then 1 else 0 := by
  by_cases h : orderedFKMeshDyadicOccupies M w z <;>
    cases hd : orderedFKTagIsDeath z.1 <;>
    simp [orderedFKDyadicOccupancyTest,orderedFKMeshDyadicCode,h,hd]

theorem orderedFKDyadicOccupancyTest_circle (z : OrderedFKDyadicIndex (E⊕V))
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
    orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1)
      (orderedFKDyadicOpenCode id orderedFKTagIsDeath w z)=
      if orderedFKMarkOccupies id w z then 1 else 0 := by
  by_cases h : orderedFKMarkOccupies id w z <;>
    cases hd : orderedFKTagIsDeath z.1 <;>
    simp [orderedFKDyadicOccupancyTest,orderedFKDyadicOpenCode,h,hd]

theorem orderedFKDyadicPhysical_occupancy_tendsto (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    Tendsto (fun M : ℕ=>fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKMeshDyadicOccupies M w z then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,(if orderedFKMarkOccupies id w z then (1:ℝ) else 0)
        ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)) := by
  let S : Finset (OrderedFKDyadicIndex (E⊕V)) := {z}
  let i : S := ⟨z,by simp [S]⟩
  let F (q : S→Bool) := orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1) (q i)
  have hF (q : S→Bool) : |F q|≤1 := by
    unfold F orderedFKDyadicOccupancyTest
    split <;> norm_num
  have h := orderedFKDyadicPhysical_cylinder_tendsto s d J hJ g hg S F hF
  have hM (M : ℕ) (w : GraphFKEdge V E M→Bool) :
      F (fun j=>orderedFKMeshDyadicCode M w j.val)=
      if orderedFKMeshDyadicOccupies M w z then 1 else 0 :=
    orderedFKDyadicOccupancyTest_mesh M w z
  have hC (w : PoissonIIDMarks ((E⊕V)×ℝ)) : F (fun j=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w j.val)=
      if orderedFKMarkOccupies id w z then 1 else 0 :=
    orderedFKDyadicOccupancyTest_circle z w
  simp_rw [hM,hC] at h
  exact h

theorem orderedPhysicalFKDyadic_occupancy_probability_le (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    (orderedPhysicalFKFreeMarkLaw s d J hJ g hg).real {w|orderedFKMarkOccupies id w z}≤
      orderedFKMarkTagRate J g z.1 * ((2:ℝ)^z.2.1)⁻¹ := by
  have hA := orderedFKMarkOccupies_measurable id measurable_id z
  rw [←integral_indicator_one hA]
  have hE : {w|orderedFKMarkOccupies id w z}.indicator (1 : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ)=
      fun w=>if orderedFKMarkOccupies id w z then 1 else 0 := by
    funext w
    simp [Set.indicator]
  rw [hE]
  have h0 : Tendsto (fun m : ℕ=>orderedFKMarkTagRate J g z.1 / ((m:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (orderedFKMarkTagRate J g z.1)
  have hlim : Tendsto (fun m : ℕ=>orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹+
      orderedFKMarkTagRate J g z.1 / ((m:ℝ)+1)) atTop
      (𝓝 (orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹)) := by
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto' (orderedFKDyadicPhysical_occupancy_tendsto s d J hJ g hg z) hlim
    (fun M=>orderedFKMeshDyadicOccupies_probability_le M s d J hJ g hg z)

end TFIMCKG
