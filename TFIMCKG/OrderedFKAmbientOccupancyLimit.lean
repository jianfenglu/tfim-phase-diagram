module
public import TFIMCKG.OrderedFKAmbientOccupancyTransfer
public import TFIMCKG.OrderedLocalPhysicalGridApproximants

/-! Uniform one- and two-cell occupancy estimates in the actual free code
limit. The pair estimate covers distinct tags even in the same time
bin and a repeated tag in disjoint (including adjacent) bins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology ENNReal

variable {K g : ℝ} {hK : 0≤K} {hg : 0<g}

private theorem orderedFK_occupancyCylinder_limit
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (D : Set OrderedFKAmbientDyadicCode) (hD : MeasurableSet D)
    (hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ))) :
    Tendsto (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real D) atTop (𝓝 (μ.real D)) := by
  have h := orderedMultitimeCylinder_finiteObservable_tendsto _ _ hμ _ hF
  simp_rw [integral_indicator_one hD] at h
  exact h

theorem orderedFKAmbientFreeDyadic_limit_occupancy_le
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag) :
    μ.real {C | orderedFKAmbientDyadicOccupied z C}≤orderedFKAmbientDyadicLocalBound K g z := by
  let D := {C : OrderedFKAmbientDyadicCode | orderedFKAmbientDyadicOccupied z C}
  have hD := orderedFKAmbientDyadicOccupied_measurable z
  have hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
    convert orderedFiniteRationalObservable_of_queries (fun _ : Unit=>z)
      (fun a=>if a ()= !(orderedFKAmbientIsDeath z.1) then (1:ℝ) else 0) using 1
    funext C
    by_cases h : C z= !(orderedFKAmbientIsDeath z.1) <;>
      simp [D,Set.indicator,orderedFKAmbientDyadicOccupied,h]
  apply le_of_tendsto (orderedFK_occupancyCylinder_limit μ hμ D hD hF)
  filter_upwards [orderedFKAmbientTag_eventually_fits z.1] with R hR
  obtain ⟨q,hq⟩ := hR
  exact orderedFKAmbientFreeDyadic_occupancy_probability_le R K hK g hg z q hq

theorem orderedFKAmbientFreeDyadic_limit_occupancy_pair_le
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (z z' : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    μ.real {C | orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C}≤
      orderedFKAmbientDyadicLocalBound K g z*orderedFKAmbientDyadicLocalBound K g z' := by
  let D := {C : OrderedFKAmbientDyadicCode | orderedFKAmbientDyadicOccupied z C ∧ orderedFKAmbientDyadicOccupied z' C}
  have hD : MeasurableSet D := (orderedFKAmbientDyadicOccupied_measurable z).inter
    (orderedFKAmbientDyadicOccupied_measurable z')
  have hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
    let Q : Bool→OrderedFKDyadicIndex OrderedFKAmbientTag := fun t=>if t then z' else z
    convert orderedFiniteRationalObservable_of_queries Q
      (fun a=>if a false= !(orderedFKAmbientIsDeath z.1) ∧
        a true= !(orderedFKAmbientIsDeath z'.1) then (1:ℝ) else 0) using 1
    funext C
    by_cases h : C z= !(orderedFKAmbientIsDeath z.1) ∧ C z'= !(orderedFKAmbientIsDeath z'.1) <;>
      simp [D,Q,Set.indicator,orderedFKAmbientDyadicOccupied,h]
  apply le_of_tendsto (orderedFK_occupancyCylinder_limit μ hμ D hD hF)
  filter_upwards [orderedFKAmbientTag_eventually_fits z.1,orderedFKAmbientTag_eventually_fits z'.1]
    with R hR hR'
  obtain ⟨q,hq⟩ := hR
  obtain ⟨q',hq'⟩ := hR'
  exact orderedFKAmbientFreeDyadic_occupancy_pair_probability_le R K hK g hg z z' hd q q' hq hq'

end TFIMCKG
