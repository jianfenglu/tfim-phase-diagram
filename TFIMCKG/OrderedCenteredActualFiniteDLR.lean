module
public import TFIMCKG.OrderedCenteredRationalBoxEmbedding
public import TFIMCKG.OrderedBoundedFiniteCylinder
public import TFIMCKG.OrderedSignedKernelExteriorContinuity

/-! Exact finite conditional cylinder in the common centered lattice
rational-coordinate space, under actual free, plus, or minus outer
walls. No signed finite DLR registration is a premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

abbrev OrderedCenteredExtBond (r R : ℕ) := OrderedRectOutsideBond (orderedCenteredDLRCore r R)

def orderedCenteredFiniteGibbs {r R : ℕ} (fit : r<R) (wall : OrderedBoxWall)
    (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [MeasurableSingletonClass (OrderedCenteredSplitSite r R)] :
    Measure OrderedGlobalRationalPath :=
  let s := orderedPhysicalSplitSrc orderedRectBondSrc
    (orderedRectOuterSrc (P:=orderedCenteredDLRCore r R)) (criticalExitInner r)
  let d := orderedPhysicalSplitDst orderedRectBondDst
    (orderedRectOuterDst (P:=orderedCenteredDLRCore r R)) (orderedCenteredDLRExit fit)
  let e := orderedCenteredDLRWallAnchor wall fit
  let W := orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline (OrderedCenteredSplitSite r R) g)
    (fun w=>orderedWorldlineSignedEnergy s d (Sum.inr ∘ e) K
      (orderedPoissonWorldlinePath w) (orderedBoxWallFixedPath R wall))
  W.map (fun w=>orderedCenteredRationalPad fit pad
    (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)))

def orderedCenteredKernelOnGlobal (r : ℕ) (g : ℝ≥0) (K : ℝ)
    (T : OrderedRationalRodArray (Site (2*r+1))→ℝ) (w : OrderedGlobalRationalPath) : ℝ :=
  orderedActualRationalInteriorKernel g orderedRectBondSrc orderedRectBondDst
    (criticalExitInner r) K T (orderedCenteredCollarRational r w)

theorem orderedCenteredActualFiniteDLR_cylinder
    {r R : ℕ} (fit : r<R) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [MeasurableSingletonClass (OrderedCenteredSplitSite r R)]
    (T : OrderedRationalRodArray (Site (2*r+1))→ℝ) (hT : Measurable T)
    (C : ℝ) (hC : 0≤C) (hTbound : ∀ w,|T w|≤C)
    (D : Set (OrderedRationalRodArray (OrderedCenteredOutsideGlobal r))) (hD : MeasurableSet D) :
    (∫ w in orderedCenteredOutsideRational r ⁻¹' D,orderedCenteredKernelOnGlobal r g K T w
      ∂orderedCenteredFiniteGibbs fit wall g K pad) =
    (∫ w in orderedCenteredOutsideRational r ⁻¹' D,T (orderedCenteredInnerRational r w)
      ∂orderedCenteredFiniteGibbs fit wall g K pad) := by
  let A := Site (2*r+1)
  let B := OrderedCenteredOuterSite r R
  let ν := orderedUniformPoissonWorldline A g
  let _ : Nonempty B := ⟨orderedCenteredDLRExit fit (0,0)⟩
  let η := orderedUniformPoissonWorldline B g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsProbabilityMeasure η := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum B) g (orderedUniformPoissonRate_tag B g)
  let s := orderedRectBondSrc (n:=2*r) (h:=2*r)
  let d := orderedRectBondDst (n:=2*r) (h:=2*r)
  let u := orderedRectOuterSrc (P:=orderedCenteredDLRCore r R)
  let v := orderedRectOuterDst (P:=orderedCenteredDLRCore r R)
  let c := criticalExitInner r
  let e := orderedCenteredDLRExit fit
  let ell := orderedCenteredDLRWallAnchor wall fit
  let b := orderedBoxWallFixedPath R wall
  let WA := OrderedPoissonWorldlineSample A
  let WB := OrderedPoissonWorldlineSample B
  let ra := fun x : WA=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath x)
  let rb := fun x : WB=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath x)
  let W := fun q : WA×WB => Real.exp (orderedWorldlineSignedEnergy s d c K
    (orderedPoissonWorldlinePath q.1) (fun i=>orderedPoissonWorldlinePath q.2 (e i)))
  let O := fun y : WB=>Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath y) b)
  let F := T ∘ ra
  let Q := orderedFiniteWorldlineInteriorMean ν W F
  let G := T ∘ orderedCenteredInnerRational r
  let H := orderedCenteredKernelOnGlobal r g K T
  let τ := fun q : WA×WB=>orderedCenteredRationalPad fit pad
    (orderedWorldlineRationalRead (orderedWorldlineSeparatedPath q))
  have hra : Measurable ra := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 _)
  have hrb : Measurable rb := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 _)
  have hmaps : Measurable (fun q : WA×WB=>orderedWorldlineRationalRead (orderedWorldlineSeparatedPath q)) := by
    apply Measurable.of_eval
    rintro ⟨a|b,t⟩
    · exact (orderedPoissonWorldlinePath_measurable a (t.1:ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable b (t.1:ℝ)).comp measurable_snd
  have hτ : Measurable τ := (orderedCenteredRationalPad_measurable fit pad).comp hmaps
  have hLaw : orderedCenteredFiniteGibbs fit wall g K pad =
      (orderedFiniteWorldlineJointLaw ν η W O).map τ := by
    have h := orderedPhysicalFiniteGibbsLaw_rationalProduct g K s d u v c e ell b
      (orderedBoxWallFixedPath_finiteJump R wall)
    have HM := congrArg (fun μ=>μ.map (orderedCenteredRationalPad fit pad)) h
    have hRead : Measurable (fun w : OrderedPoissonWorldlineSample (OrderedCenteredSplitSite r R) =>
        orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) :=
      Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.1:ℝ))
    rw [Measure.map_map (orderedCenteredRationalPad_measurable fit pad) hRead,
      Measure.map_map (orderedCenteredRationalPad_measurable fit pad) hmaps] at HM
    exact HM
  have hG : Measurable G := hT.comp (Measurable.of_eval (fun _=>measurable_pi_apply _))
  have hH : Measurable H :=
    (orderedActualRationalInteriorKernel_measurable g s d c K T hT).comp
      (Measurable.of_eval (fun _=>measurable_pi_apply _))
  have hF : Measurable F := hT.comp hra
  have hObs (q : WA×WB) : G (τ q)=F q.1 := by
    unfold G F τ
    simp only [Function.comp_apply,orderedCenteredInnerRational_pad]
    rfl
  have hKernel (q : WA×WB) : H (τ q)=Q q.2 := by
    unfold H orderedCenteredKernelOnGlobal τ Q orderedFiniteWorldlineInteriorMean
    rw [orderedCenteredCollarRational_pad]
    have ht : (fun z : CriticalSquareExit r×OrderedWorldlineRationalTime =>
        orderedWorldlineRationalRead (orderedWorldlineSeparatedPath q) (.inr (e z.1),z.2)) =
      orderedWorldlineRationalRead (fun i=>orderedPoissonWorldlinePath q.2 (e i)) := rfl
    rw [ht,orderedActualRationalInteriorKernel_read g s d c K T _]
    · rfl
    · exact fun i=>orderedPoissonWorldline_spin_finiteJump q.2 (e i)
  let S := (orderedCenteredOuterOnlyPad fit pad ∘ rb) ⁻¹' D
  have hS : MeasurableSet S := ((orderedCenteredOuterOnlyPad_measurable fit pad).comp hrb) hD
  have hOut : τ ⁻¹'(orderedCenteredOutsideRational r ⁻¹' D)=Prod.snd ⁻¹' S := by
    ext q
    change orderedCenteredOutsideRational r (τ q)∈D ↔ (orderedCenteredOuterOnlyPad fit pad (rb q.2))∈D
    unfold τ
    rw [orderedCenteredOutsideRational_pad]
    rfl
  have hCyl : MeasurableSet (orderedCenteredOutsideRational r ⁻¹' D) :=
    (Measurable.of_eval (fun _=>measurable_pi_apply _)) hD
  have hW : Measurable W := by
    have hCol : Measurable (fun x : OrderedRationalRodArray B =>
        fun z : CriticalSquareExit r × OrderedWorldlineRationalTime => x (e z.1,z.2)) :=
      Measurable.of_eval (fun _=>measurable_pi_apply _)
    have hm := (orderedRationalInsideWeightEnergy_measurable s d c K).comp
      (hra.prodMap (hCol.comp hrb))
    have hEq (q : WA×WB) :
        orderedRationalInsideWeightEnergy s d c K (ra q.1)
          (orderedWorldlineRationalRead (fun i=>orderedPoissonWorldlinePath q.2 (e i))) =
        orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath q.1)
          (fun i=>orderedPoissonWorldlinePath q.2 (e i)) :=
      orderedRationalInsideWeightEnergy_read s d c K _ _
        (orderedPoissonWorldline_spin_finiteJump q.1) (fun i=>orderedPoissonWorldline_spin_finiteJump q.2 (e i))
    have hfun : W = (fun q : WA×WB=>Real.exp (orderedRationalInsideWeightEnergy s d c K
        (ra q.1) ((fun z : CriticalSquareExit r × OrderedWorldlineRationalTime=>rb q.2 (e z.1,z.2))))) := funext (fun q=>congrArg Real.exp (hEq q).symm)
    rw [hfun]
    exact Real.measurable_exp.comp hm
  have hO : Measurable O := by
    have hm := (orderedRationalWorldlineEnergy_measurable u v ell K b).comp hrb
    have he (q : WB) := orderedRationalWorldlineEnergy_read u v ell K b (orderedPoissonWorldlinePath q)
      (orderedPoissonWorldline_spin_finiteJump q) (orderedBoxWallFixedPath_finiteJump R wall)
    have hfun : O = fun q=>Real.exp (orderedRationalWorldlineEnergy u v ell K b (rb q)) :=
      funext (fun q=>congrArg Real.exp (he q).symm)
    rw [hfun]
    exact Real.measurable_exp.comp hm
  let CW := |K| * ((Fintype.card (OrderedRectBond (2*r) (2*r)):ℝ)+(Fintype.card (CriticalSquareExit r):ℝ))
  let CO := |K| * ((Fintype.card (OrderedCenteredExtBond r R):ℝ)+(Fintype.card (orderedBoxWallLabel R wall):ℝ))
  have hWB (q : WA×WB) : Real.exp (-CW)≤W q ∧ W q≤Real.exp CW := by
    have hb := abs_le.mp (orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath q.1)
      (fun i=>orderedPoissonWorldlinePath q.2 (e i)))
    exact ⟨Real.exp_le_exp.mpr hb.1,Real.exp_le_exp.mpr hb.2⟩
  have hOB (q : WB) : Real.exp (-CO)≤O q ∧ O q≤Real.exp CO := by
    have hb := abs_le.mp (orderedSignedEnergy_abs_bound u v ell K (orderedPoissonWorldlinePath q) b)
    exact ⟨Real.exp_le_exp.mpr hb.1,Real.exp_le_exp.mpr hb.2⟩
  change (∫ w in orderedCenteredOutsideRational r ⁻¹' D,H w
    ∂orderedCenteredFiniteGibbs fit wall g K pad) =
    (∫ w in orderedCenteredOutsideRational r ⁻¹' D,G w
    ∂orderedCenteredFiniteGibbs fit wall g K pad)
  rw [hLaw,setIntegral_map hCyl hH.aestronglyMeasurable hτ.aemeasurable,
    setIntegral_map hCyl hG.aestronglyMeasurable hτ.aemeasurable,hOut]
  simp_rw [hKernel,hObs]
  exact (orderedFiniteWorldlineJointLaw_cylinder_of_bounded ν η W O F S hS hW hO hF
    (Real.exp (-CW)) (Real.exp CW) (Real.exp (-CO)) (Real.exp CO) C
    (Real.exp_pos _) (Real.exp_pos _) hC hWB hOB (fun _=>hTbound _)).symm

end TFIMCKG
