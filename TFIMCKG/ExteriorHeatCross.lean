module
public import TFIMCKG.ExteriorMixtureEntropy
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Infinitesimal Beurling-Deny inequality for a positive heat
semigroup, as used in the first step of Lemma 4.8. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorGeneratorEnergy (G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) : ℝ :=
  (Yᴴ * (-(G Y))).trace.re

theorem exterior_semigroup_scalar_derivative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T : A→ℝ) (hC : Continuous T)
    (hAdd : ∀ X Y : A, T (X+Y)=T X+T Y)
    (hSmul : ∀ (c : ℝ) (X : A), T (c • X)=c*T X) (G : A) :
    HasDerivAt (fun t : ℝ=>T (NormedSpace.exp (t • G))) (T G) 0 := by
  let L : A→L[ℝ]ℝ :=
    { toLinearMap := {
        toFun := T
        map_add' := hAdd
        map_smul' := hSmul }
      cont := hC }
  have hh := hasDerivAt_exp_smul_const G (0:ℝ)
  simp only [zero_smul,NormedSpace.exp_zero,one_mul] at hh
  exact L.hasFDerivAt.comp_hasDerivAt (0:ℝ) hh

theorem exterior_semigroup_scalar_tangent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T : A→ℝ) (hC : Continuous T)
    (hAdd : ∀ X Y : A, T (X+Y)=T X+T Y)
    (hSmul : ∀ (c : ℝ) (X : A), T (c • X)=c*T X) (G : A)
    (h0 : T 1 = 0) (hpos : ∀ t : ℝ, 0≤t → 0≤T (NormedSpace.exp (t • G))) :
    0≤T G := by
  have hh := exterior_semigroup_scalar_derivative T hC hAdd hSmul G
  have hlim := hh.tendsto_slope_zero_right
  have hz : T (NormedSpace.exp ((0:ℝ) • G)) = 0 := by
    rwa [zero_smul,NormedSpace.exp_zero]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  simp only [hz,zero_add,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (hpos _ ht'.le)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem exterior_heat_cross_nonnegative (G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (hpos : ∀ t : ℝ,0≤t → ∀ X : Matrix n n ℂ, X.PosSemidef →
      (NormedSpace.exp (t • G) X).PosSemidef)
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A*B=0) :
    0≤(A*(G B)).trace.re := by
  let A' := Matrix n n ℂ→L[ℂ] Matrix n n ℂ
  let iA : NormedAlgebra ℝ A' := .restrictScalars ℝ ℂ _
  let +nondep : NormedAlgebra ℝ A' := iA
  let G' : A' := G
  let tr := Matrix.traceLinearMap n ℂ ℂ
  have hC : Continuous (fun K : A' => (A*(K B)).trace.re) :=
    Complex.continuous_re.comp (tr.continuous_of_finiteDimensional.comp
      (continuous_const.mul ((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) B).continuous)))
  let T (K : A') := (A*(K B)).trace.re
  have ha (K L : A') : T (K+L)=T K+T L := by
    change (A*(K B+L B)).trace.re=(A*(K B)).trace.re+(A*(L B)).trace.re
    rw [mul_add,Matrix.trace_add,Complex.add_re]
  have hs (c : ℝ) (K : A') : T (c • K)=c*T K := by
    change (A*(c • K B)).trace.re=c*(A*(K B)).trace.re
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  have hz : T 1 = 0 := by
    unfold T
    rw [one_apply_eq_self,hAB,Matrix.trace_zero,Complex.zero_re]
  have hT := @exterior_semigroup_scalar_tangent A' inferInstance iA inferInstance T hC ha hs G' hz
  apply hT
  intro t ht
  have h := matrix_weighted_trace_mono hA (hpos t ht B hB).nonneg
  change 0≤(A*(NormedSpace.exp (t • G) B)).trace.re
  simpa only [mul_zero,Matrix.trace_zero,Complex.zero_re] using h

theorem exterior_heat_positive_parts_energy (G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (hpos : ∀ t : ℝ,0≤t → ∀ X : Matrix n n ℂ, X.PosSemidef →
      (NormedSpace.exp (t • G) X).PosSemidef)
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A*B=0) :
    exteriorGeneratorEnergy G A+exteriorGeneratorEnergy G B≤exteriorGeneratorEnergy G (A-B) := by
  have hBA : B*A=0 := by
    have h := congrArg Matrix.conjTranspose hAB
    rwa [Matrix.conjTranspose_mul,hA.isHermitian.eq,hB.isHermitian.eq,Matrix.conjTranspose_zero] at h
  have h1 := exterior_heat_cross_nonnegative G hpos A B hA hB hAB
  have h2 := exterior_heat_cross_nonnegative G hpos B A hB hA hBA
  unfold exteriorGeneratorEnergy
  simp only [Matrix.conjTranspose_sub,hA.isHermitian.eq,hB.isHermitian.eq,map_sub,
    mul_sub,sub_mul,mul_neg,Matrix.trace_neg,Matrix.trace_sub,Complex.neg_re,Complex.sub_re]
  linarith only [h1,h2]

end TFIMCKG
