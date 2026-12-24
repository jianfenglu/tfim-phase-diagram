module
public import TFIMCKG.ClassicalUniformCKGEntropy
public import TFIMCKG.ClassicalDiagonalKMS
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The literature gives a Gross inequality, not the logarithmic-edge
inequality used by Gaussian CKG. The conversion is uniform without
passing through a spectral gap or minimum stationary mass. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix

private theorem classical_gross_log_edge_roots {x y : ℝ} (hy : 0<y) (hxy : y≤x) :
    4*(x-y)^2≤(x^2-y^2)*(Real.log (x^2)-Real.log (y^2)) := by
  have hx := hy.trans_le hxy
  have hsum : 0<x+y := by positivity
  let z := (x-y)/(x+y)
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hxy) hsum.le
  have hz₁ : z<1 := (div_lt_one hsum).mpr (by linarith)
  have hfrac : (1+z)/(1-z)=x/y := by
    have h₁ : 1+z=(2*x)/(x+y) := by unfold z; field_simp [hsum.ne'] <;> ring
    have h₂ : 1-z=(2*y)/(x+y) := by unfold z; field_simp [hsum.ne'] <;> ring
    rw [h₁,h₂]
    field_simp [hsum.ne',hy.ne'] <;> ring
  have hl := Real.sum_range_le_log_div hz hz₁ 1
  rw [hfrac,Real.log_div hx.ne' hy.ne'] at hl
  have hm : z≤(1/2)*(Real.log x-Real.log y) := by simpa using hl
  have hlog : 2*(x-y)≤ (x+y)*(Real.log x-Real.log y) := by
    have hh := (div_le_iff₀ hsum).mp (show (x-y)/(x+y)≤(1/2)*(Real.log x-Real.log y) from hm)
    calc
      _ ≤ 2*((1/2)*(Real.log x-Real.log y)*(x+y)) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hxy)
  simp only [Real.log_pow,Nat.cast_ofNat]
  nlinarith only [hmul]

/-- The exact square-root/logarithmic edge comparison. -/
theorem classical_gross_log_edge {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    4*(Real.sqrt a-Real.sqrt b)^2≤(a-b)*(Real.log a-Real.log b) := by
  rcases le_total (Real.sqrt b) (Real.sqrt a) with h|h
  · simpa only [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] using
      classical_gross_log_edge_roots (Real.sqrt_pos.mpr hb) h
  · have hh := classical_gross_log_edge_roots (Real.sqrt_pos.mpr ha) h
    rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hh
    convert hh using 1 <;> ring

theorem classical_gross_dirichlet_to_log_edge {L : ℕ}
    (π : ClassicalConfiguration L → ℝ) (r : Site L → ClassicalConfiguration L → ℝ)
    (hπ : ∀ s,0≤π s) (hr : ∀ x s,0≤r x s) (f : ClassicalConfiguration L → ℝ) (hf : ∀s,0<f s) :
    4*classicalDirichlet π r (fun s=>Real.sqrt (f s))≤classicalLogEdgeForm π r f := by
  unfold classicalDirichlet classicalLogEdgeForm
  rw [←mul_assoc,mul_comm 4 (1/2:ℝ),mul_assoc,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_assoc (π s*r x s),mul_left_comm 4 (π s*r x s)]
  exact mul_le_mul_of_nonneg_left (classical_gross_log_edge (hf _) (hf _)) (mul_nonneg (hπ s) (hr x s))

/-- Gross certificate for positive normalized densities, with the
ordered-edge factor one half used in the cited literature. -/
def HasClassicalGrossForRates {L : ℕ} (b : Boundary) (K c : ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) : Prop :=
  ∀ f : ClassicalConfiguration L → ℝ, (∀ s,0<f s) →
    (∑ s,classicalGibbsProb b K s*f s)=1 →
      c*classicalRelativeEntropy (classicalGibbsProb b K) f≤
        classicalDirichlet (classicalGibbsProb b K) r (fun s=>Real.sqrt (f s))

theorem classical_heatBath_MLSI_from_Gross {L : ℕ} (b : Boundary) (K c : ℝ)
    (hG : HasClassicalGrossForRates (L:=L) b K c (classicalHBRate b K)) :
    HasClassicalHeatBathMLSI (L:=L) b K (4*c) := by
  intro f hf h1
  change (4*c)*classicalRelativeEntropy _ _≤classicalLogEdgeForm _ (classicalHBRate b K) _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hG f hf h1) (by norm_num : 0≤(4:ℝ))).trans
    (classical_gross_dirichlet_to_log_edge _ _ (fun s=>(classicalGibbsProb_pos b K s).le)
      (fun x s=>(classicalHeatBathFlipRate_pos (classicalFlipEnergy b K x s)).le) f hf)

/-- Uniform lower bound on a heat-bath's actual flip rate. -/
def classicalHeatBathRateFloor (K : ℝ) : ℝ := (1+Real.exp (8*|K|))⁻¹

theorem classicalHeatBathRateFloor_pos (K : ℝ) : 0<classicalHeatBathRateFloor K := by
  unfold classicalHeatBathRateFloor
  positivity

theorem classicalHeatBathRateFloor_le {L : ℕ} (b : Boundary) (K : ℝ)
    (x : Site L) (s : ClassicalConfiguration L) :
    classicalHeatBathRateFloor K≤classicalHBRate b K x s := by
  unfold classicalHeatBathRateFloor classicalHBRate classicalHeatBathFlipRate
  apply inv_anti₀ (by positivity)
  exact add_le_add le_rfl (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_classicalFlipEnergy_le b K x s)))

theorem classical_heatBath_MLSI_from_unit_rate_Gross {L : ℕ} (b : Boundary) (K c : ℝ)
    (hG : HasClassicalGrossForRates (L:=L) b K c (fun _ _=>1)) :
    HasClassicalHeatBathMLSI (L:=L) b K (4*(classicalHeatBathRateFloor K*c)) := by
  apply classical_heatBath_MLSI_from_Gross
  intro f hf h1
  let π := classicalGibbsProb (L:=L) b K
  let F := fun s=>Real.sqrt (f s)
  let m := classicalHeatBathRateFloor K
  have hScale : m*classicalDirichlet π (fun _ _=>1) F=
      classicalDirichlet π (fun _ _=>m) F := by
    unfold classicalDirichlet
    rw [←mul_assoc,mul_comm m (1/2:ℝ),mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hG f hf h1) (classicalHeatBathRateFloor_pos K).le).trans
  rw [hScale]
  exact classicalDirichlet_rate_mono π (fun s=>(classicalGibbsProb_pos b K s).le) _ _
    (classicalHeatBathRateFloor_le b K) F

end TFIMCKG
