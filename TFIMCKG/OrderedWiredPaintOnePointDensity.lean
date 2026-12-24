module
public import TFIMCKG.OrderedFKAmbientWiredPaintConsumer

/-! A correctly registered true pinned paint has mean spin equal to
the probability of its unbounded hit flag. Thus the separate density
input can be supplied by the positive physical plus mean once the
moving trace has been identified. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal

theorem orderedFKColorTrace_single_allTrue_dirac {I : Type} [Fintype I] [Subsingleton I]
    (i : I) (T : OrderedFKColorTrace I) (h : T.1 i i=true) :
    orderedFKColorTrace_allTrue (Measure.dirac true) T=
      if T.2 i=true then 1 else (1/2:ℝ) := by
  by_cases hi : T.2 i=true
  · have hf (j : I) : T.2 j=true := (Subsingleton.elim i j) ▸ hi
    have hEmpty : orderedFKColorTrace_freeLabels T=∅ := by
      simp [orderedFKColorTrace_freeLabels,hf]
    rw [orderedFKColorTrace_allTrue,hEmpty,Finset.card_empty,pow_zero,one_mul,if_pos ⟨i,hi⟩,if_pos hi]
    simp [measureReal_def]
  · have hf (j : I) : T.2 j=false := by
      have he : T.2 j=T.2 i := congrArg T.2 (Subsingleton.elim j i)
      exact he.trans (Bool.eq_false_of_not_eq_true hi)
    have ht (j k : I) : T.1 j k=true := by
      rw [Subsingleton.elim j i,Subsingleton.elim k i]
      exact h
    have hFull : orderedFKColorTrace_freeLabels T={fun _=>true} := by
      unfold orderedFKColorTrace_freeLabels
      ext f
      simp [hf,ht,show Nonempty I from ⟨i⟩,eq_comm]
    have hn : ¬∃ j,T.2 j=true := fun ⟨j,hj⟩=>Bool.false_ne_true ((hf j).symm.trans hj)
    rw [orderedFKColorTrace_allTrue,hFull,Finset.card_singleton,pow_one,if_neg hn,if_neg hi,mul_one]
    norm_num

theorem orderedRationalPointSpinMean_eq_twice_plus
    (μ : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μ] (p : OrderedRationalFKPoint) :
    (∫ w,spin (w p) ∂μ)=2*μ.real (orderedPositiveRationalCylinder {p})-1 := by
  let D := orderedPositiveRationalCylinder {p}
  let f := D.indicator (1 : OrderedGlobalRationalPath→ℝ)
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable {p}
  have hIntegrable : Integrable f μ := (integrable_const (1:ℝ)).indicator hD
  have hf (w : OrderedGlobalRationalPath) : spin (w p)=2*f w-1 := by
    have h : w∈D ↔ w p=true := by simp [D,orderedPositiveRationalCylinder]
    cases he : w p <;> norm_num [f,Set.indicator,h,he,spin]
  simp_rw [hf]
  rw [integral_sub (hIntegrable.const_mul 2) (integrable_const 1),integral_const_mul,
    show (∫ w,f w ∂μ)=μ.real D from integral_indicator_one hD]
  simp [D]

theorem orderedInfiniteFKRationalPaintLaw_plus_mean_eq_density
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set Ω}
    (A : OrderedInfiniteFKColorAddresses μ inside)
    (hEquiv : ∀ᵐ w ∂μ,OrderedFKReachedEquivalence inside w) (p : OrderedRationalFKPoint) :
    (∫ w,spin (w p) ∂orderedInfiniteFKRationalPaintLaw A (Measure.dirac true)) =
      μ.real (orderedContinuumFKUnbounded inside (orderedRationalFKPoint_real p)) := by
  let S : Finset OrderedRationalFKPoint := {p}
  let i : S := ⟨p,by simp [S]⟩
  letI : Subsingleton S :=
    ⟨fun j k=>Subtype.ext ((Finset.mem_singleton.mp j.property).trans
      (Finset.mem_singleton.mp k.property).symm)⟩
  let D := orderedContinuumFKUnbounded inside (orderedRationalFKPoint_real p)
  let f := D.indicator (1 : Ω→ℝ)
  have hD : MeasurableSet D := A.unbounded_measurable _
  have hfi : Integrable f μ := (integrable_const (1:ℝ)).indicator hD
  have he : (fun w=>orderedFKColorTrace_allTrue (Measure.dirac true)
      (orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w))=ᵐ[μ]
      fun w=>(1/2:ℝ)+(1/2:ℝ)*f w := by
    filter_upwards [hEquiv] with w hw
    let T := orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w
    have hi : T.1 i i=true := by
      unfold T orderedInfiniteFKColorTrace
      simp only [if_pos (hw.refl (orderedFKRationalObservation S i))]
    change orderedFKColorTrace_allTrue (Measure.dirac true) T = _
    rw [orderedFKColorTrace_single_allTrue_dirac i T hi]
    have hFlag : T.2 i=true ↔ w∈D := by
      unfold T orderedInfiniteFKColorTrace
      change ((if w∈D then true else false)=true) ↔ w∈D
      by_cases h : w∈D <;> simp [h]
    by_cases h : w∈D
    · rw [if_pos (hFlag.mpr h)]
      simp [f,Set.indicator,h]
      norm_num
    · rw [if_neg (fun hh=>h (hFlag.mp hh))]
      simp [f,Set.indicator,h]
  rw [orderedRationalPointSpinMean_eq_twice_plus _ p,
    orderedInfiniteFKRationalPaintLaw_allTrue A (Measure.dirac true) S,integral_congr_ae he,
    integral_add (integrable_const _) (hfi.const_mul _),integral_const_mul,
    show (∫ w,f w ∂μ)=μ.real D from integral_indicator_one hD]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  ring

end TFIMCKG
