module
public import TFIMCKG.OrderedActualPoissonSignedEnvelope
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Relabel every mark while retaining its real time, chronological
index, and total count. This is not a statement about mesh cylinders
only: exact transport holds on the raw marked-list space. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter ProbabilityTheory
open scoped Classical NNReal ENNReal BigOperators

section Marks
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

def orderedPoissonMarkMap (f : A→B) (z : PoissonIIDMarks A) : PoissonIIDMarks B :=
  ⟨z.1,f∘z.2⟩

theorem orderedPoissonMarkMap_measurable (f : A→B) (hf : Measurable f) :
    Measurable (orderedPoissonMarkMap f) := by
  apply (measurable_markList_iff _).mpr
  intro n
  exact (measurable_markList_insert n).comp (Measurable.of_eval
    (fun i=>hf.comp (measurable_pi_apply i)))

theorem orderedPoissonIIDMarkLaw_map (f : A→B) (hf : Measurable f)
    (r : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ] :
    (poissonIIDMarkLaw r μ).map (orderedPoissonMarkMap f) =
      poissonIIDMarkLaw r (μ.map f) := by
  let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm := orderedPoissonMarkMap_measurable f hf
  unfold poissonIIDMarkLaw
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (measurable_markList_insert n)]
  have H : (orderedPoissonMarkMap f ∘ (fun v : Fin n→A=>(⟨n,v⟩ : PoissonIIDMarks A))) =
      (fun v : Fin n→B=>(⟨n,v⟩ : PoissonIIDMarks B)) ∘ (fun v : Fin n→A=>fun i=>f (v i)) := rfl
  let q : (Fin n→A)→(Fin n→B) := fun v i=>f (v i)
  let j : (Fin n→B)→PoissonIIDMarks B := fun v=>⟨n,v⟩
  have hq : Measurable q := Measurable.of_eval (fun i=>hf.comp (measurable_pi_apply i))
  have hj : Measurable j := measurable_markList_insert n
  rw [H,←Measure.map_map hj hq]
  have hP : (Measure.pi (fun _ : Fin n=>μ)).map q =
      Measure.pi (fun _ : Fin n=>μ.map f) :=
    Measure.pi_map_pi (fun _=>hf.aemeasurable)
  rw [hP]

end Marks

section Tags
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

theorem orderedPoissonTagLaw_relabel (e : A≃B) (p : A→ℝ≥0) :
    (poissonTagLaw p).map e=poissonTagLaw (p∘e.symm) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton b)]
  have he : e ⁻¹' {b} = {e.symm b} := by ext x; simp [← Equiv.eq_symm_apply]
  rw [he,poissonTagLaw_singleton,poissonTagLaw_singleton]
  rfl

theorem orderedMarkedPoissonCircleLaw_relabel (e : A≃B) (p : A→ℝ≥0) (hp : ∑ i,p i=1)
    (r : ℝ≥0) :
    (markedPoissonCircleLaw r p).map (orderedPoissonMarkMap (Prod.map e id)) =
      markedPoissonCircleLaw r (p∘e.symm) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast hp
  have hE : Measurable (Prod.map (⇑e) (id : ℝ→ℝ)) :=
    (measurable_of_countable e).prodMap measurable_id
  unfold markedPoissonCircleLaw
  rw [orderedPoissonIIDMarkLaw_map _ hE,←Measure.map_prod_map _ _ (measurable_of_countable e) measurable_id,
    orderedPoissonTagLaw_relabel,Measure.map_id]

end Tags

end TFIMCKG
