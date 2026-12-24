module
public import TFIMCKG.OrderedRationalRodGridDistance

/-! The true physical one-rod marginal supplies uniform expectation
bounds for finite-grid defects, with no fitted jump-count input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology BigOperators

theorem orderedAmbientRodObservable_firstMoment {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hInterior : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (G : OrderedSingleRationalRod→ℝ) (hG : Measurable G) (B c : ℝ)
    (hc : 0≤c) (hG0 : ∀ w,0≤G w) (hGB : ∀ w,G w≤B)
    (hPhys : ∀ w, G (orderedSingletonRationalReadout x w)≤c*(orderedWorldlineTotalMarks w:ℝ)) :
    (∫ X,G (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X)
      ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+2*(g:ℝ))*c := by
  let A := OrderedSingletonSite x
  let ν := orderedUniformPoissonWorldline A g
  let f := orderedSingletonRationalReadout x
  let μ := orderedAmbientRationalGibbs R wall g K pad
  let read := orderedGlobalRationalRod (orderedCenteredPhysicalSite R x)
  let C := ENNReal.ofReal (Real.exp (8*|K|))
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  let _ : IsFiniteMeasure (C • ν.map f) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hDom : μ.map read≤C • ν.map f := orderedAmbientOneRod_marginal_le x hR hInterior wall pad g K
  have hI : Integrable G (C • ν.map f) :=
    (integrable_const B).mono' hG.aestronglyMeasurable
      (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hG0 y)]; exact hGB y))
  have hIbase : Integrable G (ν.map f) :=
    (integrable_const B).mono' hG.aestronglyMeasurable
      (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hG0 y)]; exact hGB y))
  have hCount := orderedSingletonPoissonReference_count_firstMoment (A:=A) g
  have hExpect : (∫ y,G y ∂ν.map f)≤c*Real.exp (2*(g:ℝ)) := by
    rw [integral_map (orderedSingletonRationalReadout_measurable x).aemeasurable hG.aestronglyMeasurable]
    calc
      _ ≤ ∫ w,c*(orderedWorldlineTotalMarks w:ℝ) ∂ν :=
        integral_mono (hIbase.comp_measurable (orderedSingletonRationalReadout_measurable x))
          (hCount.1.const_mul c) hPhys
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hCount.2 hc
  rw [←integral_map (orderedGlobalRationalRod_measurable _).aemeasurable hG.aestronglyMeasurable]
  calc
    _ ≤ ∫ y,G y ∂(C • ν.map f) := integral_mono_measure hDom (ae_of_all _ hG0) hI
    _ ≤ _ := by
      rw [integral_smul_measure,smul_eq_mul,show C.toReal=Real.exp (8*|K|) from ENNReal.toReal_ofReal (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (8*|K|)*(c*Real.exp (2*(g:ℝ))) :=
          mul_le_mul_of_nonneg_left hExpect (Real.exp_pos _).le
        _ = _ := by rw [Real.exp_add]; ring

private theorem orderedSingletonCut_card_le {R : ℕ} (x : Site (2*R+1))
    (w : OrderedPoissonWorldlineSample (OrderedSingletonSite x)) :
    ((Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=orderedSingletonSelected x)).image
      (fun i=>(w.2.2 i).2)).card≤orderedWorldlineTotalMarks w := by
  refine Finset.card_image_le.trans ?_
  unfold orderedWorldlineTotalMarks
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem orderedAmbientRodGridGap_expectation {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hInterior : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (M L : ℕ)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (∫ X,orderedRodGridGap M L (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X)
      ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+2*(g:ℝ))*(2*(1/((M:ℝ)+1)+1/((L:ℝ)+1))) := by
  apply orderedAmbientRodObservable_firstMoment x hR hInterior wall pad g K _ 
    (orderedFiniteRationalObservable_measurable (orderedRodGridGap_finite M L)) 2 _
    (by positivity) (orderedRodGridGap_nonneg M L) (orderedRodGridGap_le_two M L)
  intro w
  let a := orderedSingletonSelected x
  let S := (Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=a)).image
    (fun i=>(w.2.2 i).2)
  have hcard : (S.card:ℝ)≤(orderedWorldlineTotalMarks w:ℝ) := by exact_mod_cast orderedSingletonCut_card_le x w
  refine (orderedPhysicalRod_twoGrid_error M L (orderedPoissonWorldlinePath w a) S
    (orderedPoissonWorldlinePath_timeMeasurable w a) (orderedPoissonWorldline_cuts w a)).trans ?_
  calc
    _ ≤ 2*(orderedWorldlineTotalMarks w:ℝ)*(1/((M:ℝ)+1)+1/((L:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
    _ = _ := by ring

theorem orderedAmbientRodGridDefect_expectation {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hInterior : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (M : ℕ)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (∫ X,orderedRodGridDefect M (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X)
      ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+2*(g:ℝ))*(2/((M:ℝ)+1)) := by
  apply orderedAmbientRodObservable_firstMoment x hR hInterior wall pad g K _
    (orderedRodGridDefect_measurable M) 2 _ (by positivity)
    (fun z=>(orderedRodGridDefect_bounds M z).1) (fun z=>(orderedRodGridDefect_bounds M z).2)
  intro w
  let a := orderedSingletonSelected x
  let S := (Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=a)).image
    (fun i=>(w.2.2 i).2)
  have hcard : (S.card:ℝ)≤(orderedWorldlineTotalMarks w:ℝ) := by exact_mod_cast orderedSingletonCut_card_le x w
  change orderedRodGridDefect M (fun t=>orderedPoissonWorldlinePath w a (t.val:ℝ))≤_
  rw [orderedRodGridDefect_read M _ (orderedPoissonWorldline_spin_finiteJump w a)]
  refine (orderedWorldline_gridHold_spinError M S _ (orderedPoissonWorldlinePath_timeMeasurable w a)
    (orderedPoissonWorldline_cuts w a)).trans ?_
  calc
    _ ≤ 2*(orderedWorldlineTotalMarks w:ℝ)/((M:ℝ)+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
    _ = _ := by ring

end TFIMCKG
