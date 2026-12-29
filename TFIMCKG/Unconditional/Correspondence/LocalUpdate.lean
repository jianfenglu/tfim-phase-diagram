module

public import TFIMCKG.Unconditional.Correspondence.LocalAction

/-!
# The physical trajectory heat bath

On the marked realization, replacing a whole trajectory uses the normalized
neighbor tilt of one independent even Poisson bridge. This proves the
conditional expectation and the resulting rate-one generator formulas.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped NNReal

variable {L : ℕ} (b : Boundary) (K : ℝ) (g : ℝ≥0) (x : Site L)

/-- Integrate the observable with only the incident interaction in the
exponent. The new path is a fresh, right-continuous one-site bridge. -/
def rodUpdateIntegral (P : Site L → ℝ → Bool) (f : OrderedUnitRodArray (Site L) → ℝ) : ℝ :=
  ∫ v, Real.exp (rodNeighborAction b K x P (rodRightPath v ())) *
    f (orderedWorldlineRealRead (Function.update P x (rodRightPath v ())))
      ∂orderedUniformPoissonWorldline Unit g

/-- The contribution of all nonincident bonds is a common scalar. -/
theorem rod_refresh_factor (P : Site L → ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    {f : OrderedUnitRodArray (Site L) → ℝ} (hf : Measurable f) :
    let A := orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
      (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal
    let ω := orderedWorldlineRealRead P
    (∫ η, Real.exp (A (rodReplace x ω η)) * f (rodReplace x ω η) ∂rodBareLaw g) =
      Real.exp (A ω - rodNeighborAction b K x P (P x)) * rodUpdateIntegral b K g x P f := by
  intro A ω
  have hA : Measurable A := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp orderedWorldlineRationalFromReal_measurable
  have hR : Measurable (rodReplace x ω) :=
    (rodReplace_measurable_full x).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun η => Real.exp (A (rodReplace x ω η)) * f (rodReplace x ω η)) :=
    (Real.measurable_exp.comp (hA.comp hR)).mul (hf.comp hR)
  unfold rodBareLaw rodUpdateIntegral
  rw [integral_map rodBareRead_measurable.aemeasurable
    (show AEStronglyMeasurable _ _ from hm.aestronglyMeasurable), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h := rod_read_action_update b K x P (rodRightPath v ()) hP
    (rodRightPath_spin_finiteJump v ())
  dsimp only at h ⊢
  unfold ω A
  rw [h, rodReplace_read, Real.exp_add, mul_assoc]

/-- The conditional normalizer is strictly positive for every exterior
realized by finite-jump paths, including at zero transverse field. -/
theorem rodUpdateIntegral_one_pos (P : Site L → ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t))) :
    0 < rodUpdateIntegral b K g x P 1 := by
  let A := orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal
  let ω := orderedWorldlineRealRead P
  have hA : Measurable A := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp orderedWorldlineRationalFromReal_measurable
  have hR : Measurable (rodReplace x ω) :=
    (rodReplace_measurable_full x).comp (measurable_const.prodMk measurable_id)
  have hpos : 0 < ∫ η, Real.exp (A (rodReplace x ω η)) ∂rodBareLaw g := by
    apply integral_exp_pos
    refine (integrable_const (Real.exp (|K| * Fintype.card (SpinSpatialBond L b)))).mono'
      (Real.measurable_exp.comp (hA.comp hR)).aestronglyMeasurable (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (rodRationalEnergy_abs_le _ _ _ _))
  have h := rod_refresh_factor b K g x P hP (f := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h
  exact pos_of_mul_pos_right (h ▸ hpos) (Real.exp_pos _).le

/-- The exterior factor cancels, leaving exactly the normalized local tilt. -/
theorem rod_refreshMean_eq_neighbor (P : Site L → ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    {f : OrderedUnitRodArray (Site L) → ℝ} (hf : Measurable f) :
    refreshMean (rodBareLaw g) (rodReplace x)
      (orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal)
      f (orderedWorldlineRealRead P) =
        rodUpdateIntegral b K g x P f / rodUpdateIntegral b K g x P 1 := by
  have hn := rod_refresh_factor b K g x P hP hf
  have hd := rod_refresh_factor b K g x P hP (f := 1) measurable_one
  dsimp only at hn
  simp only [Pi.one_apply, mul_one] at hd
  unfold refreshMean
  rw [hn, hd, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The manuscript's conditional update for every bounded measurable test,
evaluated on the actual periodically closed, right-continuous realization. -/
theorem rod_condExp_eq_neighbor (hL : 0 < L) {f : OrderedUnitRodArray (Site L) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g,
      ((rodMeasure L b K g)[f | rodExterior x]) (orderedWorldlineRealRead (rodRightPath w)) =
        rodUpdateIntegral b K g x (rodRightPath w) f /
        rodUpdateIntegral b K g x (rodRightPath w) 1 := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have h := rod_condExp_eq_refreshMean b K g hL x hf hB
  unfold Filter.EventuallyEq at h
  have hmap := rodMarkedMeasure_map_rightRead b K g hL
  have h' := (Measure.tendsto_ae_map
    (μ := rodMarkedMeasure L b K g) rodRightRead_measurable.aemeasurable)
  rw [hmap] at h'
  filter_upwards [h'.eventually h] with w hw
  exact hw.trans (rod_refreshMean_eq_neighbor b K g x _ (rodRightPath_spin_finiteJump w) hf)

/-- Rate one per site, with an independent even Poisson path tilted by the
interaction with the adjacent paths. No global time factor is present. -/
theorem rodHeatBathGenerator_eq_neighbor (hL : 0 < L)
    {f : OrderedUnitRodArray (Site L) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g,
      rodHeatBathGenerator (rodMeasure L b K g) f (orderedWorldlineRealRead (rodRightPath w)) =
        ∑ y : Site L, (rodUpdateIntegral b K g y (rodRightPath w) f /
          rodUpdateIntegral b K g y (rodRightPath w) 1 -
            f (orderedWorldlineRealRead (rodRightPath w))) := by
  filter_upwards [ae_all_iff.mpr (fun y => rod_condExp_eq_neighbor b K g y hL hf hB)] with w hw
  exact Finset.sum_congr rfl fun y _ => congrArg (· - f (orderedWorldlineRealRead (rodRightPath w)))
    (hw y)

/-- The actual quadratic form is the mean squared residual for the explicit
normalized neighbor update, summed over sites. -/
theorem rodDirichlet_eq_neighbor (hL : 0 < L) {f : OrderedUnitRodArray (Site L) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    rodDirichlet (rodMeasure L b K g) f =
      ∑ y : Site L, ∫ w, (f (orderedWorldlineRealRead (rodRightPath w)) -
        rodUpdateIntegral b K g y (rodRightPath w) f /
          rodUpdateIntegral b K g y (rodRightPath w) 1) ^ 2 ∂rodMarkedMeasure L b K g := by
  let _ := rodMeasure_isProbability b K g hL
  rw [rodDirichlet_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let F := fun ω => (f ω - ((rodMeasure L b K g)[f | rodExterior y]) ω) ^ 2
  have hF : Measurable F :=
    (hf.sub (stronglyMeasurable_condExp.measurable.mono (rodExterior_le y) le_rfl)).pow_const 2
  have hmap := integral_map (μ := rodMarkedMeasure L b K g)
    (f := F) rodRightRead_measurable.aemeasurable hF.aestronglyMeasurable
  rw [rodMarkedMeasure_map_rightRead b K g hL] at hmap
  change (∫ ω, F ω ∂rodMeasure L b K g) = _
  rw [hmap]
  apply integral_congr_ae
  filter_upwards [rod_condExp_eq_neighbor b K g y hL hf hB] with w hw
  simp only [F, Function.comp_apply, hw]

end TFIMCKG
