module
public import TFIMCKG.OrderedPoissonTaggedRelabel

/-! Exact marked (not just rational) closed-worldline reference
equivariance. Parity closure is preserved rod by rod. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter ProbabilityTheory
open scoped Classical NNReal ENNReal BigOperators

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

def orderedWorldlineSampleRelabel (e : A≃B) (w : OrderedPoissonWorldlineSample A) :
    OrderedPoissonWorldlineSample B :=
  (w.1∘e.symm,orderedPoissonMarkMap (Prod.map e id) w.2)

theorem orderedWorldlineSampleRelabel_measurable (e : A≃B) :
    Measurable (orderedWorldlineSampleRelabel e) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval (fun b=>(measurable_pi_apply (e.symm b)).comp measurable_fst)
  · exact (orderedPoissonMarkMap_measurable _ ((measurable_of_countable e).prodMap measurable_id)).comp
      measurable_snd

theorem orderedWorldlineRelabel_prefixCount (e : A≃B) (w : OrderedPoissonWorldlineSample A)
    (x : A) (t : ℝ) :
    orderedWorldlinePrefixCount (orderedWorldlineSampleRelabel e w).2 (e x) t =
      orderedWorldlinePrefixCount w.2 x t := by
  simp only [orderedWorldlinePrefixCount,orderedWorldlineSampleRelabel,orderedPoissonMarkMap,
    Function.comp_apply,Prod.map, id_eq,Equiv.apply_eq_iff_eq]
  rfl

theorem orderedWorldlineRelabel_path (e : A≃B) (w : OrderedPoissonWorldlineSample A)
    (x : A) (t : ℝ) :
    orderedPoissonWorldlinePath (orderedWorldlineSampleRelabel e w) (e x) t =
      orderedPoissonWorldlinePath w x t := by
  unfold orderedPoissonWorldlinePath
  rw [orderedWorldlineRelabel_prefixCount]
  simp only [orderedWorldlineSampleRelabel,Function.comp_apply,Equiv.symm_apply_apply]

theorem orderedWorldlineRelabel_closes (e : A≃B) :
    orderedWorldlineSampleRelabel e ⁻¹' orderedPoissonWorldlineCloses =
      orderedPoissonWorldlineCloses := by
  ext w
  change (∀ y : B,orderedWorldlinePrefixCount (orderedWorldlineSampleRelabel e w).2 y 1 % 2=0) ↔
    (∀ x : A,orderedWorldlinePrefixCount w.2 x 1 % 2=0)
  constructor
  · intro h x
    simpa only [orderedWorldlineRelabel_prefixCount] using h (e x)
  · intro h y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [orderedWorldlineRelabel_prefixCount] using h x

theorem orderedFairWorldlineSigns_relabel (e : A≃B) :
    (orderedFairWorldlineSigns A).map (fun x=>x∘e.symm) =
      orderedFairWorldlineSigns B := by
  let f : (A→Bool)→(B→Bool) := fun x=>x∘e.symm
  have hf : Measurable f := Measurable.of_eval (fun x=>measurable_pi_apply (e.symm x))
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hf (measurableSet_singleton b)]
  have he : f ⁻¹' {b} = {b∘e} := by
    ext a
    change f a=b ↔ a=b∘e
    constructor
    · intro h
      funext x
      have hx := congrFun h (e x)
      simpa [f,Function.comp_apply] using hx
    · intro h
      subst a
      funext y
      simp [f,Function.comp_apply]
  rw [he]
  simp [orderedFairWorldlineSigns,Measure.smul_apply,Fintype.card_congr e]

theorem orderedUniformPoissonRaw_relabel (e : A≃B) (g : ℝ≥0) :
    (orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)).map
      (orderedWorldlineSampleRelabel e) =
    orderedPoissonWorldlineRaw (orderedUniformPoissonRate B g) (orderedUniformPoissonTag B) := by
  have he : orderedUniformPoissonRate A g=orderedUniformPoissonRate B g := by
    simp [orderedUniformPoissonRate,Fintype.card_congr e]
  have hp : orderedUniformPoissonTag A∘e.symm=orderedUniformPoissonTag B := by
    funext x
    simp [orderedUniformPoissonTag,Fintype.card_congr e]
  have hf : Measurable (fun x : A→Bool=>x∘e.symm) :=
    Measurable.of_eval (fun x=>measurable_pi_apply (e.symm x))
  have hm : Measurable (orderedPoissonMarkMap (Prod.map (⇑e) (id : ℝ→ℝ))) :=
    orderedPoissonMarkMap_measurable _ ((measurable_of_countable e).prodMap measurable_id)
  let _ : IsProbabilityMeasure (poissonTagLaw (orderedUniformPoissonTag A)) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast orderedUniformPoissonTag_sum A
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw (orderedUniformPoissonRate A g)
      (orderedUniformPoissonTag A)) := by
    unfold markedPoissonCircleLaw
    infer_instance
  unfold orderedPoissonWorldlineRaw
  calc
    _ = ((orderedFairWorldlineSigns A).map (fun x=>x∘e.symm)).prod
      ((markedPoissonCircleLaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)).map
        (orderedPoissonMarkMap (Prod.map (⇑e) (id : ℝ→ℝ)))) :=
      (Measure.map_prod_map _ _ hf hm).symm
    _ = _ := by rw [orderedFairWorldlineSigns_relabel,
      orderedMarkedPoissonCircleLaw_relabel e _ (orderedUniformPoissonTag_sum A),he,hp]

theorem orderedUniformPoissonWorldline_relabel (e : A≃B) (g : ℝ≥0) :
    (orderedUniformPoissonWorldline A g).map (orderedWorldlineSampleRelabel e) =
      orderedUniformPoissonWorldline B g := by
  let f := orderedWorldlineSampleRelabel e
  let μ := orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)
  let ν := orderedPoissonWorldlineRaw (orderedUniformPoissonRate B g) (orderedUniformPoissonTag B)
  let C := orderedPoissonWorldlineCloses (V:=A)
  let D := orderedPoissonWorldlineCloses (V:=B)
  have hf : Measurable f := orderedWorldlineSampleRelabel_measurable e
  have hC : MeasurableSet C := orderedPoissonWorldlineCloses_measurable
  have hD : MeasurableSet D := orderedPoissonWorldlineCloses_measurable
  have hν : μ.map f=ν := orderedUniformPoissonRaw_relabel e g
  have he : f ⁻¹' D=C := orderedWorldlineRelabel_closes e
  change (ProbabilityTheory.cond μ C).map f=ProbabilityTheory.cond ν D
  ext H hH
  rw [Measure.map_apply hf hH,ProbabilityTheory.cond_apply hC,ProbabilityTheory.cond_apply hD,
    ←hν,Measure.map_apply hf hD,Measure.map_apply hf (hD.inter hH),
    Set.preimage_inter,he]

end TFIMCKG
