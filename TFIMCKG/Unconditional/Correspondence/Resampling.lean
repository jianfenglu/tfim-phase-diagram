module

public import TFIMCKG.Unconditional.Correspondence.Refresh
public import TFIMCKG.Unconditional.Correspondence.Reference

/-!
# Exact one-site trajectory resampling

A new site trajectory is sampled from the one-site Poisson bridge and
tilted by the Gibbs weight with that site replaced. Conditional expectations
are computed on the original path space of the trajectory gap.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped NNReal

section Energy

variable {V E : Type} [Fintype E]

/-- A bound on every array, including those outside the physical path support. -/
theorem rodRationalEnergy_abs_le (s d : E → V) (K : ℝ)
    (w : V × OrderedWorldlineRationalTime → Bool) :
    |orderedRationalWorldlineEnergy s d (Empty.elim : Empty → V) K Empty.elim w| ≤
      |K| * Fintype.card E := by
  let u := fun M => orderedRationalWorldlineMeshEnergy M s d (Empty.elim : Empty → V)
    K Empty.elim w
  have hu (M : ℕ) : |u M| ≤ |K| * Fintype.card E := by
    have hspin (a : Bool) : |spin a| = 1 := by cases a <;> norm_num [spin]
    simp only [u, orderedRationalWorldlineMeshEnergy, Fintype.sum_empty, add_zero, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : E, (1:ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold orderedRationalSpinMeshAverage
        rw [abs_div, abs_of_pos (by positivity : 0 < (M:ℝ)+1), div_le_iff₀ (by positivity)]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, hspin])
      _ = _ := by simp
  have hlo (M : ℕ) := (abs_le.mp (hu M)).1
  have hhi (M : ℕ) := (abs_le.mp (hu M)).2
  refine abs_le.mpr ⟨le_limsup_of_le (isBoundedUnder_of ⟨_, hhi⟩) ?_,
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlo) (Eventually.of_forall hhi)⟩
  intro c hc
  obtain ⟨n,hn⟩ := hc.exists
  exact (hlo n).trans hn

end Energy

variable {L : ℕ}

/-- The entire path at site x is replaced. No other coordinate is changed. -/
def rodReplace (x : Site L) (ω : OrderedUnitRodArray (Site L))
    (η : OrderedUnitWorldlineTime → Bool) : OrderedUnitRodArray (Site L) :=
  fun z => if z.1 = x then η z.2 else ω z

theorem rodReplace_twice (x : Site L) (ω : OrderedUnitRodArray (Site L))
    (η ξ : OrderedUnitWorldlineTime → Bool) :
    rodReplace x (rodReplace x ω η) ξ = rodReplace x ω ξ := by
  funext z
  by_cases h : z.1 = x <;> simp [rodReplace, h]

theorem rodReplace_exterior (x : Site L) (s : Set (OrderedUnitRodArray (Site L)))
    (hs : MeasurableSet[rodExterior x] s) (ω : OrderedUnitRodArray (Site L))
    (η : OrderedUnitWorldlineTime → Bool) : rodReplace x ω η ∈ s ↔ ω ∈ s := by
  obtain ⟨t,_,rfl⟩ := hs
  simp only [Set.mem_preimage]
  have he : (fun z : {y : Site L // y ≠ x} × OrderedUnitWorldlineTime =>
      rodReplace x ω η (z.1.val,z.2)) = fun z => ω (z.1.val,z.2) := by
    funext z
    simp [rodReplace, z.1.property]
  rw [he]

theorem rodReplace_measurable (x : Site L) :
    Measurable[(rodExterior x).prod inferInstance] (Function.uncurry (rodReplace x)) := by
  let π := fun (ω : OrderedUnitRodArray (Site L)) =>
    (fun z => ω (z.1.val,z.2) : OrderedUnitRodArray {y : Site L // y ≠ x})
  have hm : Measurable[rodExterior x] π := comap_measurable π
  let : MeasurableSpace (OrderedUnitRodArray (Site L)) := rodExterior x
  apply Measurable.of_eval
  rintro ⟨y,t⟩
  by_cases h : y = x
  · simp only [Function.uncurry, rodReplace, h, ↓reduceIte]
    exact (measurable_pi_apply t).comp measurable_snd
  · simp only [Function.uncurry, rodReplace, h, ↓reduceIte]
    exact ((measurable_pi_apply (⟨y,h⟩,t)).comp hm).comp measurable_fst

theorem rodReplace_measurable_full (x : Site L) :
    Measurable (Function.uncurry (rodReplace x)) := by
  apply Measurable.of_eval
  rintro ⟨y,t⟩
  by_cases hy : y = x
  · simp only [Function.uncurry, rodReplace, hy, ↓reduceIte]
    exact (measurable_pi_apply t).comp measurable_snd
  · simp only [Function.uncurry, rodReplace, hy, ↓reduceIte]
    exact (measurable_pi_apply (y,t)).comp measurable_fst

theorem rodReplace_preserving (x : Site L) (g : ℝ≥0) :
    let μ := (Measure.pi (fun _ : Site L => rodBareLaw g)).map
      (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm
    MeasurePreserving (Function.uncurry (rodReplace x)) (μ.prod (rodBareLaw g)) μ := by
  let ν := rodBareLaw g
  let A := Measure.pi (fun _ : Site L => ν)
  let e := (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm
  let T := Prod.map e (id : (OrderedUnitWorldlineTime → Bool) → _)
  let U := fun z : (Site L → OrderedUnitWorldlineTime → Bool) ×
      (OrderedUnitWorldlineTime → Bool) => Function.update z.1 x z.2
  have he : MeasurePreserving e A (A.map e) := ⟨e.measurable, rfl⟩
  have hT : MeasurePreserving T (A.prod ν) ((A.map e).prod ν) := he.prod (MeasurePreserving.id _)
  have hU : MeasurePreserving U (A.prod ν) A := product_refresh_preserving ν x
  have hcomp : Function.uncurry (rodReplace x) ∘ T = e ∘ U := by
    funext z p
    change (if p.1 = x then z.2 p.2 else z.1 p.1 p.2) = Function.update z.1 x z.2 p.1 p.2
    by_cases h : p.1 = x <;> simp [h, Function.update_of_ne]
  intro μ
  refine ⟨rodReplace_measurable_full x, ?_⟩
  change Measure.map _ ((A.map e).prod ν) = A.map e
  rw [← hT.map_eq, Measure.map_map (rodReplace_measurable_full x) hT.measurable, hcomp]
  exact (he.comp hU).map_eq

/-- Full-trajectory conditional expectation with the exact normalized Gibbs
weight. The exterior consists of the readings at all other sites. -/
theorem rod_condExp_eq_refreshMean (b : Boundary) (K : ℝ) (g : ℝ≥0)
    (hL : 0 < L) (x : Site L) {f : OrderedUnitRodArray (Site L) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    (rodMeasure L b K g)[f | rodExterior x] =ᵐ[rodMeasure L b K g]
      refreshMean (rodBareLaw g) (rodReplace x)
        (orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
          (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal) f := by
  let μ := (Measure.pi (fun _ : Site L => rodBareLaw g)).map
    (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm.measurable.aemeasurable).mpr
      inferInstance
  rw [rodMeasure_eq_productGibbsWeight b K g hL]
  exact condExp_eq_refreshMean μ (rodBareLaw g) (rodReplace_preserving x g) (rodReplace_twice x)
    ((orderedRationalWorldlineEnergy_measurable _ _ _ _ _).comp
      orderedWorldlineRationalFromReal_measurable) (fun _ => rodRationalEnergy_abs_le _ _ K _)
    hf hB (rodExterior_le x) (rodReplace_measurable x) (rodReplace_exterior x)

end TFIMCKG
