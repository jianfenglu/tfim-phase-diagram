module
public import TFIMCKG.OrderedSingletonPhysicalChart
public import TFIMCKG.OrderedOneRodMarginalBound

/-! The physical one-rod marginal of the canonical finite Gibbs box
is dominated by the actual even Poisson bridge times exp(8|K|).
The chosen rod is strictly interior; all exterior wall fields remain
on the outside factor and can be arbitrarily large in number. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal BigOperators

def orderedGlobalRationalRod (z : ℤ×ℤ) (X : OrderedGlobalRationalPath) :
    OrderedWorldlineRationalTime→Bool := fun t=>X (z,t)

theorem orderedGlobalRationalRod_measurable (z : ℤ×ℤ) :
    Measurable (orderedGlobalRationalRod z) :=
  Measurable.of_eval (fun _=>measurable_pi_apply _)

def orderedSingletonRationalReadout {R : ℕ} (x : Site (2*R+1))
    (a : OrderedPoissonWorldlineSample (OrderedSingletonSite x)) :
    OrderedWorldlineRationalTime→Bool :=
  fun t=>orderedPoissonWorldlinePath a (orderedSingletonSelected x) (t.val:ℝ)

theorem orderedSingletonRationalReadout_measurable {R : ℕ} (x : Site (2*R+1)) :
    Measurable (orderedSingletonRationalReadout x) :=
  Measurable.of_eval (fun t=>orderedPoissonWorldlinePath_measurable (orderedSingletonSelected x) (t.val:ℝ))

theorem orderedAmbientOneRod_marginal_le {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hInterior : ¬ criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (orderedAmbientRationalGibbs R wall g K pad).map
      (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x)) ≤
    ENNReal.ofReal (Real.exp (8*|K|)) •
      (orderedUniformPoissonWorldline (OrderedSingletonSite x) g).map (orderedSingletonRationalReadout x) := by
  let P := orderedSingletonRectCore x
  let A := OrderedSingletonSite x
  let B := OrderedSingletonOutside x
  let E := OrderedRectInsideBond P
  let H := OrderedRectMixedBond P
  let F := OrderedRectOutsideBond P
  let I := OrderedPoissonWorldlineSample A
  let J := OrderedPoissonWorldlineSample B
  let _ : Nonempty B := orderedSingletonOutside_nonempty x hR
  let s : E→A := orderedRectInnerSrc
  let d : E→A := orderedRectInnerDst
  let u : F→B := orderedRectOuterSrc
  let v : F→B := orderedRectOuterDst
  let a : H→A := fun e=>(orderedRectMixedEndpoints e).1
  let b : H→B := fun e=>(orderedRectMixedEndpoints e).2
  let ell := orderedSingletonWallAnchor x hInterior wall
  let ext := orderedBoxWallFixedPath R wall
  let ν := orderedUniformPoissonWorldline A g
  let η := orderedUniformPoissonWorldline B g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsProbabilityMeasure η := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum B) g (orderedUniformPoissonRate_tag B g)
  let W (q : I×J) := Real.exp (orderedWorldlineSignedEnergy s d a K
    (orderedPoissonWorldlinePath q.1) (fun i=>orderedPoissonWorldlinePath q.2 (b i)))
  let O (q : J) := Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath q) ext)
  let e := Equiv.sumCompl P
  let X := fun q : OrderedPoissonWorldlineSample (A⊕B)=>
    orderedWorldlineRationalRead (orderedPoissonWorldlinePath q)
  let Y := fun q : I×J=>orderedWorldlineRationalRead (orderedWorldlineSeparatedPath q)
  let f (z : OrderedRationalRodArray (A⊕B)) : OrderedWorldlineRationalTime→Bool :=
    fun t=>z (.inl (orderedSingletonSelected x),t)
  have hX : Measurable X := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ))
  have hY : Measurable Y := by
    apply Measurable.of_eval
    rintro ⟨a'|b',t⟩
    · exact (orderedPoissonWorldlinePath_measurable a' (t.val:ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable b' (t.val:ℝ)).comp measurable_snd
  have hf : Measurable f := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have hHe : ∀ j,e (.inr (ell j))=orderedAmbientBoxWallAnchor R wall j := by
    intro j
    rfl
  have hAmb := orderedAmbientGibbs_via_chart e (orderedRectSplitEdgeEquiv P)
    (orderedPhysicalSplitSrc s u a) (orderedPhysicalSplitDst d v b)
    (orderedRectSplit_incidence P) wall (Sum.inr∘ell) hHe g K pad
  have hProd := orderedPhysicalFiniteGibbsLaw_rationalProduct g K s d u v a b ell ext
    (orderedBoxWallFixedPath_finiteJump R wall)
  have hIdent : (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x))∘orderedAmbientChartReadout e pad =
      f∘X := by
    funext q t
    change (if hz : ∃ y, orderedCenteredPhysicalSite R (e y) = orderedCenteredPhysicalSite R x then
      orderedPoissonWorldlinePath q hz.choose (t.val:ℝ) else pad) =
      orderedPoissonWorldlinePath q (.inl (orderedSingletonSelected x)) (t.val:ℝ)
    have hz : ∃ y, orderedCenteredPhysicalSite R (e y) = orderedCenteredPhysicalSite R x :=
      ⟨.inl (orderedSingletonSelected x),rfl⟩
    rw [dite_eq_left hz]
    have he : hz.choose=Sum.inl (orderedSingletonSelected x) :=
      e.injective (orderedCenteredPhysicalSite_inj R hz.choose_spec)
    rw [he]
  have hChartM : Measurable (orderedAmbientChartReadout e pad) := by
    rw [show orderedAmbientChartReadout e pad = orderedAmbientRationalReadout R pad ∘ orderedWorldlineSampleRelabel e
      from funext (orderedAmbientChartReadout_eq e pad)]
    exact (orderedAmbientRationalReadout_measurable R pad).comp (orderedWorldlineSampleRelabel_measurable e)
  have hRlaw : (orderedAmbientRationalGibbs R wall g K pad).map
      (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x)) =
      ((orderedFiniteWorldlineJointLaw ν η W O).map Prod.fst).map (orderedSingletonRationalReadout x) := by
    rw [←hAmb,Measure.map_map (orderedGlobalRationalRod_measurable _) hChartM,
      hIdent,←Measure.map_map hf hX,hProd,Measure.map_map hf hY,
      Measure.map_map (orderedSingletonRationalReadout_measurable x) measurable_fst]
    rfl
  let C := 4*|K|
  let C' := |K| *((Fintype.card F:ℝ)+(Fintype.card (orderedBoxWallLabel R wall):ℝ))
  have hW (q : I×J) : Real.exp (-C)≤W q ∧ W q≤Real.exp C := by
    have hcard : (Fintype.card H:ℝ)≤4 := by exact_mod_cast orderedSingletonMixed_card_le x
    have hzero : Fintype.card E=0 := Fintype.card_eq_zero
    have h := orderedSignedEnergy_abs_bound s d a K (orderedPoissonWorldlinePath q.1)
      (fun i=>orderedPoissonWorldlinePath q.2 (b i))
    rw [hzero,Nat.cast_zero,zero_add] at h
    have h' : |orderedWorldlineSignedEnergy s d a K (orderedPoissonWorldlinePath q.1)
        (fun i=>orderedPoissonWorldlinePath q.2 (b i))|≤C := h.trans (by
          unfold C
          rw [mul_comm 4]
          exact mul_le_mul_of_nonneg_left hcard (abs_nonneg K))
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h').1,Real.exp_le_exp.mpr (abs_le.mp h').2⟩
  have hO (q : J) : Real.exp (-C')≤O q ∧ O q≤Real.exp C' := by
    have h := abs_le.mp (orderedSignedEnergy_abs_bound u v ell K (orderedPoissonWorldlinePath q) ext)
    exact ⟨Real.exp_le_exp.mpr h.1,Real.exp_le_exp.mpr h.2⟩
  have hWm : Measurable W := by
    let B' : J→OrderedRationalRodArray H := fun y=>orderedWorldlineRationalRead (fun i=>orderedPoissonWorldlinePath y (b i))
    let A' : I→OrderedRationalRodArray A := fun y=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath y)
    have ha' : Measurable A' := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ))
    have hb' : Measurable B' := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable (b z.1) (z.2.val:ℝ))
    have heq : W = Real.exp ∘ (fun z : OrderedRationalRodArray A×OrderedRationalRodArray H =>
        orderedRationalInsideWeightEnergy s d a K z.1 z.2) ∘ Prod.map A' B' := by
      funext q
      exact congrArg Real.exp (orderedRationalInsideWeightEnergy_read s d a K
        (orderedPoissonWorldlinePath q.1) (fun j=>orderedPoissonWorldlinePath q.2 (b j))
        (orderedPoissonWorldline_spin_finiteJump q.1)
        (fun j=>orderedPoissonWorldline_spin_finiteJump q.2 (b j))).symm
    rw [heq]
    exact Real.measurable_exp.comp ((orderedRationalInsideWeightEnergy_measurable s d a K).comp (ha'.prodMap hb'))
  have hOm : Measurable O := by
    have hR' : Measurable (fun q : J=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath q)) :=
      Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ))
    have hEq : O = Real.exp ∘ orderedRationalWorldlineEnergy u v ell K ext ∘
        (fun q : J=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath q)) := by
      funext q
      exact congrArg Real.exp (orderedRationalWorldlineEnergy_read u v ell K ext
        (orderedPoissonWorldlinePath q) (orderedPoissonWorldline_spin_finiteJump q)
        (orderedBoxWallFixedPath_finiteJump R wall)).symm
    rw [hEq]
    exact Real.measurable_exp.comp ((orderedRationalWorldlineEnergy_measurable u v ell K ext).comp hR')
  have h := orderedJointGibbs_firstMarginal_le ν η W O hWm hOm _ _ _ _
    (Real.exp_pos (-C)) (Real.exp_pos C).le (Real.exp_pos (-C')) hW hO
  rw [hRlaw]
  have h' := Measure.map_mono h (orderedSingletonRationalReadout_measurable x)
  rw [Measure.map_smul _ (orderedSingletonRationalReadout_measurable x).aemeasurable,
    ←Real.exp_sub,show C-(-C)=8*|K| by unfold C; ring] at h'
  exact h'

end TFIMCKG
