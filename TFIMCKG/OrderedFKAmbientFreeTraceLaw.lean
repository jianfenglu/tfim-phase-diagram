module
public import TFIMCKG.OrderedFKAmbientNativePartitionReadout
public import TFIMCKG.OrderedInfiniteFKColorCylinders

/-! Flag-free finite observation traces on the already registered full-box
free FK laws. No variable-size observation word or wired flag is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology

def orderedFKIntrinsicColorTrace {I Ω : Type} (E : I→I→Set Ω) (w : Ω) :
    OrderedFKColorTrace I :=
  (fun i j=>if w∈E i j then true else false, fun _=>false)

theorem orderedFKIntrinsicColorTrace_measurable {I Ω : Type} [MeasurableSpace Ω]
    (E : I→I→Set Ω) (hE : ∀ i j,MeasurableSet (E i j)) :
    Measurable (orderedFKIntrinsicColorTrace E) :=
  (Measurable.of_eval fun i=>Measurable.of_eval fun j=>
    Measurable.ite (hE i j) measurable_const measurable_const).prodMk measurable_const

theorem orderedFKIntrinsicColorTrace_preimage_atom {I Ω : Type} [Fintype I]
    (E : I→I→Set Ω) (c : OrderedFKColorTrace I) :
    orderedFKIntrinsicColorTrace E ⁻¹' {c} =
      if ∀ i,c.2 i=false then
        orderedFKPartitionWord (fun z : I×I=>E z.1 z.2) Finset.univ
          (fun z=>c.1 z.1 z.2)
      else ∅ := by
  classical
  ext w
  by_cases h : ∀ i,c.2 i=false
  · rw [if_pos h]
    have hd : (fun _ : I=>false)=c.2 := funext fun i=>(h i).symm
    simp only [Set.mem_preimage,Set.mem_singleton_iff,orderedFKIntrinsicColorTrace,
      Prod.ext_iff,hd,true_and, and_true,orderedFKPartitionWord,Set.mem_setOf_eq,
      Finset.mem_univ,true_implies]
    constructor
    · intro he z
      have H := congrFun (congrFun he z.1) z.2
      by_cases hz : w∈E z.1 z.2 <;> cases hc : c.1 z.1 z.2 <;> simp_all
    · intro he
      funext i j
      specialize he (i,j)
      by_cases hz : w∈E i j <;> cases hc : c.1 i j <;> simp_all
  · rw [if_neg h]
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
    intro H
    exact h (fun i=>(congrFun (congrArg Prod.snd H) i).symm)

def orderedFKAmbientFiniteFreeTrace (S : Finset OrderedRationalFKPoint) (R : ℕ) :
    OrderedFKAmbientDyadicCode→OrderedFKColorTrace S :=
  orderedFKIntrinsicColorTrace (fun i j=>orderedFKAmbientInsideConnection R
    (orderedFKRationalObservation S i) (orderedFKRationalObservation S j))

def orderedFKAmbientInfiniteFreeTrace (S : Finset OrderedRationalFKPoint) :
    OrderedFKAmbientDyadicCode→OrderedFKColorTrace S :=
  orderedFKIntrinsicColorTrace (fun i j=>orderedContinuumFKReached
    orderedFKAmbientInsideConnection (orderedFKRationalObservation S i)
    (orderedFKRationalObservation S j))

theorem orderedFKAmbientFiniteFreeTrace_measurable (S : Finset OrderedRationalFKPoint) (R : ℕ) :
    Measurable (orderedFKAmbientFiniteFreeTrace S R) :=
  orderedFKIntrinsicColorTrace_measurable _ (fun _ _=>orderedFKAmbientInsideConnection_measurable R _ _)

theorem orderedFKAmbientInfiniteFreeTrace_measurable (S : Finset OrderedRationalFKPoint) :
    Measurable (orderedFKAmbientInfiniteFreeTrace S) :=
  orderedFKIntrinsicColorTrace_measurable _ (fun _ _=>MeasurableSet.iUnion (fun R=>
    orderedFKAmbientInsideConnection_measurable R _ _))

def orderedFKAmbientFiniteFreeTraceLaw (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Finset OrderedRationalFKPoint) (R : ℕ) :
    Measure (OrderedFKColorTrace S) :=
  (orderedFKAmbientFreeDyadicLaw R K hK g hg).map (orderedFKAmbientFiniteFreeTrace S R)

theorem orderedFKAmbientFiniteFreeTraceLaw_probability (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Finset OrderedRationalFKPoint) (R : ℕ) :
    IsProbabilityMeasure (orderedFKAmbientFiniteFreeTraceLaw K g hK hg S R) := by
  letI := orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
  exact (Measure.isProbabilityMeasure_map_iff
    (orderedFKAmbientFiniteFreeTrace_measurable S R).aemeasurable).mpr inferInstance

theorem orderedFKAmbientFreeTraceLaw_atom_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S) :
    Tendsto (fun R=>(orderedFKAmbientFiniteFreeTraceLaw K g hK hg S R).real {c}) atTop
      (𝓝 (((μ:Measure OrderedFKAmbientDyadicCode).map (orderedFKAmbientInfiniteFreeTrace S)).real {c})) := by
  have hfin (R : ℕ) :
      (orderedFKAmbientFiniteFreeTraceLaw K g hK hg S R).real {c} =
        (orderedFKAmbientFreeDyadicLaw R K hK g hg).real
          (orderedFKAmbientFiniteFreeTrace S R ⁻¹' {c}) := by
    rw [orderedFKAmbientFiniteFreeTraceLaw,measureReal_def,Measure.map_apply
      (orderedFKAmbientFiniteFreeTrace_measurable S R) (measurableSet_singleton _),measureReal_def]
  have hinf :
      (((μ:Measure OrderedFKAmbientDyadicCode).map (orderedFKAmbientInfiniteFreeTrace S)).real {c}) =
        (μ:Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientInfiniteFreeTrace S ⁻¹' {c}) := by
    rw [measureReal_def,Measure.map_apply (orderedFKAmbientInfiniteFreeTrace_measurable S)
      (measurableSet_singleton _),measureReal_def]
  simp_rw [hfin,hinf,orderedFKAmbientFiniteFreeTrace,orderedFKAmbientInfiniteFreeTrace,
    orderedFKIntrinsicColorTrace_preimage_atom]
  by_cases h : ∀ i,c.2 i=false
  · simp only [if_pos h]
    exact orderedFKAmbientFinitePartitionWord_tendsto K g hK hg μ hμ hSupp
      (fun z : S×S=>orderedFKRationalObservation S z.1) (fun z=>orderedFKRationalObservation S z.2)
      Finset.univ (fun z=>c.1 z.1 z.2)
  · simp only [if_neg h,measureReal_empty]
    exact tendsto_const_nhds

end TFIMCKG
