module
public import TFIMCKG.OrderedNativeFromOrdinaryPhaseLimits

/-! Literal global spin flip changes the pinned wall sign but leaves
the physical spatial bonds and every temporal mark unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal BigOperators Topology Interval

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

def orderedMarkedSpinFlip (w : OrderedPoissonWorldlineSample V) : OrderedPoissonWorldlineSample V :=
  (fun x=> !(w.1 x),w.2)

theorem orderedMarkedSpinFlip_measurable : Measurable (orderedMarkedSpinFlip (V:=V)) :=
  (Measurable.of_eval (fun x=>(measurable_of_countable Bool.not).comp
    ((measurable_pi_apply x).comp measurable_fst))).prodMk measurable_snd

theorem orderedMarkedSpinFlip_path (w : OrderedPoissonWorldlineSample V) (x : V) (t : ℝ) :
    orderedPoissonWorldlinePath (orderedMarkedSpinFlip w) x t =
      !(orderedPoissonWorldlinePath w x t) := by
  unfold orderedPoissonWorldlinePath
  change (if orderedWorldlinePrefixCount w.2 x t % 2 = 0 then !(w.1 x) else !(!(w.1 x))) =
    !(if orderedWorldlinePrefixCount w.2 x t % 2 = 0 then w.1 x else !(w.1 x))
  split_ifs <;> rfl

theorem orderedFairWorldlineSigns_flip :
    (orderedFairWorldlineSigns V).map (fun a x=> !(a x)) = orderedFairWorldlineSigns V := by
  let f : (V→Bool)→(V→Bool) := fun a x=> !(a x)
  have hf : Measurable f := Measurable.of_eval (fun x=>(measurable_of_countable Bool.not).comp
    (measurable_pi_apply x))
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hf (measurableSet_singleton b)]
  have hpre : f ⁻¹' {b} = {f b} := by
    ext a
    change f a=b ↔ a=f b
    have hi (σ : V→Bool) : f (f σ)=σ := by funext x; simp [f]
    constructor
    · intro h
      rw [←h,hi]
    · intro h
      rw [h,hi]
  rw [hpre]
  simp [orderedFairWorldlineSigns,Measure.smul_apply]

theorem orderedPoissonWorldlineBridge_flip (r : ℝ≥0) (p : V→ℝ≥0)
    (hprob : ∑ x,p x=1) :
    (orderedPoissonWorldlineBridge r p).map (orderedMarkedSpinFlip (V:=V)) =
      orderedPoissonWorldlineBridge r p := by
  let f := orderedMarkedSpinFlip (V:=V)
  let ν := orderedPoissonWorldlineRaw r p
  let C := orderedPoissonWorldlineCloses (V:=V)
  have hf : Measurable f := orderedMarkedSpinFlip_measurable
  have hC : MeasurableSet C := orderedPoissonWorldlineCloses_measurable
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast hprob
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := by
    unfold markedPoissonCircleLaw
    infer_instance
  have hν : ν.map f=ν := by
    let h : (V→Bool)→(V→Bool) := fun a x=> !(a x)
    have hh : Measurable h := Measurable.of_eval
      (fun x=>(measurable_of_countable Bool.not).comp (measurable_pi_apply x))
    change ((orderedFairWorldlineSigns V).prod (markedPoissonCircleLaw r p)).map
      (Prod.map h id) = _
    rw [←Measure.map_prod_map _ _ hh measurable_id,orderedFairWorldlineSigns_flip,Measure.map_id]
    rfl
  have hpre : f ⁻¹' C=C := rfl
  change (ProbabilityTheory.cond ν C).map f=ProbabilityTheory.cond ν C
  ext D hD
  rw [Measure.map_apply hf hD,ProbabilityTheory.cond_apply hC,ProbabilityTheory.cond_apply hC,
    ←hν,Measure.map_apply hf hC,Measure.map_apply hf (hC.inter hD),Set.preimage_inter,hpre,hν]

private theorem orderedSpin_not (b : Bool) : spin (!b)=-spin b := by cases b <;> norm_num [spin]

theorem orderedSignedEnergy_markedFlip (s d : E→V) (c : H→V) (K : ℝ)
    (ext : H→ℝ→Bool) (w : OrderedPoissonWorldlineSample V) :
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath (orderedMarkedSpinFlip w))
      (fun j t=> !(ext j t))=orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) ext := by
  unfold orderedWorldlineSignedEnergy
  simp only [orderedMarkedSpinFlip_path,orderedSpin_not,neg_mul_neg]

def orderedRationalGlobalSpinFlip (X : OrderedGlobalRationalPath) : OrderedGlobalRationalPath :=
  fun z=> !(X z)

theorem orderedRationalGlobalSpinFlip_measurable : Measurable orderedRationalGlobalSpinFlip :=
  Measurable.of_eval (fun z=>(measurable_of_countable Bool.not).comp (measurable_pi_apply z))

theorem orderedAmbientReadout_spinFlip (R : ℕ) (pad : Bool)
    (w : OrderedPoissonWorldlineSample (Site (2*R+1))) :
    orderedAmbientRationalReadout R (!pad) (orderedMarkedSpinFlip w)=
      orderedRationalGlobalSpinFlip (orderedAmbientRationalReadout R pad w) := by
  funext z
  unfold orderedRationalGlobalSpinFlip orderedAmbientRationalReadout orderedAmbientRationalPad
  by_cases h : ∃ x, orderedCenteredPhysicalSite R x=z.1
  · simp only [dif_pos h,orderedWorldlineRationalRead,orderedMarkedSpinFlip_path]
  · simp only [dif_neg h]

theorem orderedAmbientMarkedGibbs_pinned_spinFlip (R : ℕ) (g : ℝ≥0) (K : ℝ) (b : Bool) :
    (orderedAmbientMarkedGibbs R (.pin b) g K).map orderedMarkedSpinFlip =
      orderedAmbientMarkedGibbs R (.pin (!b)) g K := by
  let A := Site (2*R+1)
  let f := orderedMarkedSpinFlip (V:=A)
  let ν := orderedUniformPoissonWorldline A g
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := criticalExitInner R
  let E (w : OrderedPoissonWorldlineSample A) :=
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=> !b)
  let E' (w : OrderedPoissonWorldlineSample A) :=
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=> b)
  have hE : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K
    (fun _ _=> !b) (fun _=>orderedFiniteJump_const _))).measEnergy
  have hEq : E'=E∘f := funext (fun w=>(orderedSignedEnergy_markedFlip s d c K (fun _ _=>b) w).symm)
  change (orderedNormalizedGibbsWeight ν E').map f=orderedNormalizedGibbsWeight ν E
  rw [hEq,orderedNormalizedGibbsWeight_map _ f orderedMarkedSpinFlip_measurable E hE]
  rw [show ν.map f=ν from orderedPoissonWorldlineBridge_flip _ _ (orderedUniformPoissonTag_sum A)]

theorem orderedAmbientRationalGibbs_pinned_spinFlip (R : ℕ) (g : ℝ≥0) (K : ℝ) (b : Bool) :
    (orderedAmbientRationalGibbs R (.pin b) g K b).map orderedRationalGlobalSpinFlip =
      orderedAmbientRationalGibbs R (.pin (!b)) g K (!b) := by
  unfold orderedAmbientRationalGibbs
  rw [Measure.map_map orderedRationalGlobalSpinFlip_measurable (orderedAmbientRationalReadout_measurable R b),
    ←orderedAmbientMarkedGibbs_pinned_spinFlip R g K b,
    Measure.map_map (orderedAmbientRationalReadout_measurable R (!b)) orderedMarkedSpinFlip_measurable]
  have he : orderedRationalGlobalSpinFlip ∘ orderedAmbientRationalReadout R b =
      orderedAmbientRationalReadout R (!b) ∘ orderedMarkedSpinFlip :=
    funext (fun w=>(orderedAmbientReadout_spinFlip R b w).symm)
  rw [he]

end TFIMCKG
