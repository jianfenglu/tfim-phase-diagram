module

public import TFIMCKG.OrderedAmbientPaddedPhysicalSupport
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional means after refreshing one coordinate

The reference law is invariant under a fresh draw of the coordinate.
Changing density by a bounded Gibbs action gives an explicit conditional
mean on the exterior sigma algebra. No regularity of the path space is needed.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped ENNReal

section Product

variable {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y]

/-- Replacing one factor by an independent sample preserves a finite product. -/
theorem product_refresh_preserving (ν : Measure Y) [IsProbabilityMeasure ν] (i : I) :
    let μ := Measure.pi (fun _ : I => ν)
    MeasurePreserving (fun z : (I → Y) × Y => Function.update z.1 i z.2) (μ.prod ν) μ := by
  intro μ
  let R := fun z : (I → Y) × Y => Function.update z.1 i z.2
  have hm : Measurable R := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j
      simpa [R] using (measurable_snd : Measurable (fun z : (I → Y) × Y => z.2))
    · simp only [R, Function.update_of_ne hj]
      exact ((measurable_pi_apply j).comp (measurable_fst : Measurable (fun z : (I → Y) × Y => z.1)))
  refine ⟨hm, Eq.symm (Measure.pi_eq ?_)⟩
  intro S hS
  let T := Function.update S i Set.univ
  have he : R ⁻¹' Set.univ.pi S = (Set.univ.pi T) ×ˢ S i := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, R]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [T, hj]
      · simpa [T, Function.update_of_ne hj] using h j
    · rintro ⟨hx,hy⟩ j
      by_cases hj : j = i
      · subst j
        simpa using hy
      · simpa [T, Function.update_of_ne hj] using hx j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS), he, Measure.prod_prod]
  dsimp only [μ]
  rw [Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => ν (S j)) (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i, ν (T j) = ∏ j ∈ Finset.univ.erase i, ν (S j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [show T j = S j from
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  simp [h, show T i = Set.univ from Function.update_self _ _ _]

end Product

section Conditional

variable {X Y : Type} {m : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

/-- A fresh independent draw, reweighted by the action of the updated array. -/
def refreshMean (ν : Measure Y) (R : X → Y → X) (E f : X → ℝ) (x : X) : ℝ :=
  (∫ y, Real.exp (E (R x y)) * f (R x y) ∂ν) / (∫ y, Real.exp (E (R x y)) ∂ν)

theorem refreshMean_measurable (ν : Measure Y) [SFinite ν] {R : X → Y → X}
    {m : MeasurableSpace X} (hR : @Measurable _ _ (@MeasurableSpace.prod _ _ m mY)
      mX (Function.uncurry R)) {E f : X → ℝ} (hE : Measurable[mX] E) (hf : Measurable[mX] f) :
    Measurable[m] (refreshMean ν R E f) := by
  have h (J : X → ℝ) (hJ : Measurable[mX] J) :
      Measurable[m] (fun x => ∫ y, J (R x y) ∂ν) := by
    have hcomp := hJ.comp hR
    exact (StronglyMeasurable.integral_prod_right
      (f := fun x y => J (R x y)) hcomp.stronglyMeasurable).measurable
  exact (h _ ((Real.measurable_exp.comp hE).mul hf)).div (h _ (Real.measurable_exp.comp hE))

private theorem exp_integrable_bounded (μ : Measure X) [IsProbabilityMeasure μ]
    {E : X → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, |E x| ≤ C) :
    Integrable (fun x => Real.exp (E x)) μ ∧ 0 < ∫ x, Real.exp (E x) ∂μ := by
  have hi : Integrable (fun x => Real.exp (E x)) μ := by
    refine (integrable_const (Real.exp C)).mono' (Real.measurable_exp.comp hE).aestronglyMeasurable
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hC x)).2
  refine ⟨hi, (Real.exp_pos (-C)).trans_le ?_⟩
  simpa using integral_mono (integrable_const (Real.exp (-C))) hi
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (hC x)).1)

theorem refreshMean_abs_le (ν : Measure Y) [IsProbabilityMeasure ν] {R : X → Y → X}
    (hR : Measurable (Function.uncurry R)) {E f : X → ℝ} (hE : Measurable E)
    {B C : ℝ} (hC : ∀ x, |E x| ≤ C) (hB : ∀ x, |f x| ≤ B) (x : X) :
    |refreshMean ν R E f x| ≤ B := by
  have hm : Measurable (R x) := hR.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hp⟩ := exp_integrable_bounded ν (hE.comp hm) (fun y => hC (R x y))
  simp only [Function.comp_apply] at hp hi
  unfold refreshMean
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm B, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const B) (ae_of_all _ (fun y => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le

private theorem setIntegral_refresh (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : X → Y → X}
    (hr : MeasurePreserving (Function.uncurry R) (μ.prod ν) μ)
    {E : X → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, |E x| ≤ C)
    {s : Set X} (hs : MeasurableSet s) (hsR : ∀ x y, R x y ∈ s ↔ x ∈ s)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x in s, f x ∂orderedNormalizedGibbsWeight μ E) =
      (∫ x in s, ∫ y, Real.exp (E (R x y)) * f (R x y) ∂ν ∂μ) /
        (∫ x, Real.exp (E x) ∂μ) := by
  let W := fun x => Real.exp (E x)
  let Z := ∫ x, W x ∂μ
  have hm : Measurable W := Real.measurable_exp.comp hE
  obtain ⟨hi,hp⟩ := exp_integrable_bounded μ hE hC
  have hg : Integrable (fun x => W x * f x) μ := by
    refine (hi.mul_const B).mono' (hm.mul hf).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
  let F := s.indicator (fun x => W x * f x)
  have hF : Measurable F := (hm.mul hf).indicator hs
  have hI : Integrable (F ∘ Function.uncurry R) (μ.prod ν) :=
    (hr.integrable_comp hF.aestronglyMeasurable).mpr (hg.indicator hs)
  have hred : (∫ x in s, W x * f x ∂μ) =
      ∫ x in s, ∫ y, W (R x y) * f (R x y) ∂ν ∂μ := by
    rw [← integral_indicator hs, ← integral_indicator hs]
    change (∫ x, F x ∂μ) = _
    have hmap := integral_map hr.measurable.aemeasurable
      (hF.aestronglyMeasurable : AEStronglyMeasurable F ((μ.prod ν).map (Function.uncurry R)))
    rw [hr.map_eq] at hmap
    rw [hmap, integral_prod (fun z => F (Function.uncurry R z)) hI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · simp [F, Set.indicator, hsR, hx, Function.uncurry]
    · simp [F, Set.indicator, hsR, hx, Function.uncurry]
  unfold orderedNormalizedGibbsWeight
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hm.div_const Z).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f hs]
  change _ = (∫ x in s, ∫ y, W (R x y) * f (R x y) ∂ν ∂μ) / Z
  rw [← hred, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (W x / Z)).toReal • f x = W x * f x / Z
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le), smul_eq_mul]
  ring

/-- In a tilted product law the conditional mean is the normalized integral
over the refreshed coordinate. The replacement forgets the old coordinate,
leaves exterior events unchanged and preserves the reference law. -/
theorem condExp_eq_refreshMean (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : X → Y → X}
    (hr : MeasurePreserving (Function.uncurry R) (μ.prod ν) μ)
    (hrr : ∀ x y z, R (R x y) z = R x z)
    {E f : X → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, |E x| ≤ C)
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hm : m ≤ mX)
    (hR : @Measurable _ _ (@MeasurableSpace.prod _ _ m mY) mX (Function.uncurry R))
    (hfix : ∀ s : Set X, MeasurableSet[m] s → ∀ x y, R x y ∈ s ↔ x ∈ s) :
    (orderedNormalizedGibbsWeight μ E)[f | m] =ᵐ[orderedNormalizedGibbsWeight μ E]
      refreshMean ν R E f := by
  let ρ := orderedNormalizedGibbsWeight μ E
  let P := refreshMean ν R E f
  let _ : IsProbabilityMeasure ρ :=
    orderedNormalizedGibbsWeight_isProbability_of_bounded μ E hE C hC
  have hP : Measurable[m] P := refreshMean_measurable ν hR hE hf
  have hPm : Measurable[mX] P := hP.mono hm le_rfl
  have hPB := refreshMean_abs_le ν hr.measurable hE hC hB
  have hfi : Integrable f ρ :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hB x))
  have hPi : Integrable P ρ :=
    (integrable_const B).mono' hPm.aestronglyMeasurable
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hPB x))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun _ _ _ => hPi.integrableOn) ?_ hP.stronglyMeasurable.aestronglyMeasurable).symm
  intro s hs _
  have hs₀ : MeasurableSet[mX] s := hm _ hs
  unfold ρ
  rw [setIntegral_refresh μ ν hr hE hC hs₀ (hfix s hs) hPm hPB,
    setIntegral_refresh μ ν hr hE hC hs₀ (hfix s hs) hf hB]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hPx (y : Y) : P (R x y) = P x := by simp only [P, refreshMean, hrr]
  have hx : Measurable[mY, mX] (R x) :=
    hr.measurable.comp (measurable_const.prodMk measurable_id)
  have hpos := (exp_integrable_bounded ν (hE.comp hx) (fun y => hC (R x y))).2
  simp only [Function.comp_apply] at hpos
  simp_rw [hPx]
  rw [integral_mul_const]
  unfold P refreshMean
  exact mul_div_cancel₀ _ hpos.ne'

end Conditional

end TFIMCKG
