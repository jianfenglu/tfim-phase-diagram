module
public import TFIMCKG.OrderedFKCoarseOccupancyPairMesh
public import TFIMCKG.OrderedFKCoarseOccupancyCircleBound

/-! Each pair of distinct physical tags has joint occupation
probability at most the product of local rates and bin lengths.
No independence is claimed. This applies to a common bin as well. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKDyadicOccupancyTest_abs_le (d b : Bool) : |orderedFKDyadicOccupancyTest d b|≤1 := by
  unfold orderedFKDyadicOccupancyTest
  split <;> norm_num

theorem orderedFKDyadicPhysical_occupancy_pair_tendsto (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) :
    Tendsto (fun M : ℕ=>fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,(if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then (1:ℝ) else 0)
        ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)) := by
  let S : Finset (OrderedFKDyadicIndex (E⊕V)) := {z,z'}
  let i : S := ⟨z,by simp [S]⟩
  let j : S := ⟨z',by simp [S]⟩
  let F (q : S→Bool) := orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1) (q i) *
    orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z'.1) (q j)
  have hF (q : S→Bool) : |F q|≤1 := by
    unfold F
    rw [abs_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (orderedFKDyadicOccupancyTest_abs_le _ _)
      (orderedFKDyadicOccupancyTest_abs_le _ _) (abs_nonneg _) (by norm_num)
  have h := orderedFKDyadicPhysical_cylinder_tendsto s d J hJ g hg S F hF
  have hM (M : ℕ) (w : GraphFKEdge V E M→Bool) :
      F (fun a=>orderedFKMeshDyadicCode M w a.val)=
      if orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' then 1 else 0 := by
    unfold F
    dsimp [i,j]
    rw [orderedFKDyadicOccupancyTest_mesh,orderedFKDyadicOccupancyTest_mesh]
    by_cases h₁ : orderedFKMeshDyadicOccupies M w z <;>
      by_cases h₂ : orderedFKMeshDyadicOccupies M w z' <;> simp [h₁,h₂]
  have hC (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
      F (fun a=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w a.val)=
      if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then 1 else 0 := by
    unfold F
    dsimp [i,j]
    rw [orderedFKDyadicOccupancyTest_circle,orderedFKDyadicOccupancyTest_circle]
    by_cases h₁ : orderedFKMarkOccupies id w z <;>
      by_cases h₂ : orderedFKMarkOccupies id w z' <;> simp [h₁,h₂]
  simp_rw [hM,hC] at h
  exact h

theorem orderedPhysicalFKDyadic_occupancy_pair_probability_le (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    (orderedPhysicalFKFreeMarkLaw s d J hJ g hg).real
      {w|orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'}≤
        (orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹) *
          (orderedFKMarkTagRate J g z'.1*((2:ℝ)^z'.2.1)⁻¹) := by
  have hA : MeasurableSet {w : PoissonIIDMarks ((E⊕V)×ℝ) |
      orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'} :=
    (orderedFKMarkOccupies_measurable id measurable_id z).inter
      (orderedFKMarkOccupies_measurable id measurable_id z')
  rw [←integral_indicator_one hA]
  have he : {w : PoissonIIDMarks ((E⊕V)×ℝ) |
      orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'}.indicator
    (1 : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) =
      fun w=>if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then 1 else 0 := by
    funext w
    simp [Set.indicator]
  rw [he]
  have h0 (a : OrderedFKDyadicIndex (E⊕V)) :
      Tendsto (fun M=>orderedFKDyadicMeshRateBound M J g a) atTop
        (𝓝 (orderedFKMarkTagRate J g a.1*((2:ℝ)^a.2.1)⁻¹)) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have H := (tendsto_const_nhds (x:=((2:ℝ)^a.2.1)⁻¹)).add h
    simpa [orderedFKDyadicMeshRateBound,one_div] using H.const_mul (orderedFKMarkTagRate J g a.1)
  exact le_of_tendsto_of_tendsto' (orderedFKDyadicPhysical_occupancy_pair_tendsto s d J hJ g hg z z')
    ((h0 z).mul (h0 z')) (fun M=>orderedFKMeshDyadicOccupies_pair_probability_le M s d J hJ g hg z z' hd)

end TFIMCKG
