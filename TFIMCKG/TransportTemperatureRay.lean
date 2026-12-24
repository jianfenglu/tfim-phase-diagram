module
public import TFIMCKG.GibbsSquareRoot
public import TFIMCKG.TransportLocalFlow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact derivative of the normalized Gibbs amplitude on a
temperature ray. The derivative of the scalar normalizer is retained. -/
@[expose] public noncomputable section
namespace TFIMCKG

open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem temperatureRay_hermitian {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (s : ℝ) :
    (s • Q).IsHermitian :=
  hQ.smul (by simp [IsSelfAdjoint])

def temperatureRayAmplitude (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (s : ℝ) : Matrix n n ℂ :=
  gibbsSqrt (s • Q) (temperatureRay_hermitian hQ s)

def temperatureRayMean (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (s : ℝ) : ℝ :=
  ((gibbsState (s • Q) (temperatureRay_hermitian hQ s))*Q).trace.re

omit [Nonempty n] in
theorem temperatureRayPartition_hasDerivAt (Q : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => partitionFunction (t • Q))
      (-((gibbsWeight (s • Q))*Q).trace.re) s := by
  let T := Complex.reCLM.comp (((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap)
  have h := T.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (-Q) s)
  have htrace (M : Matrix n n ℂ) : T M = M.trace.re := rfl
  change HasDerivAt (fun t : ℝ => T (NormedSpace.exp (t • (-Q))))
    (T (NormedSpace.exp (s • (-Q)) * (-Q))) s at h
  simpa only [htrace,partitionFunction,gibbsWeight,smul_neg,mul_neg,Matrix.trace_neg,Complex.neg_re] using h

theorem temperatureRayAmplitude_hasDerivAt (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (s : ℝ) :
    HasDerivAt (temperatureRayAmplitude Q hQ)
      (((temperatureRayMean Q hQ s / 2) • temperatureRayAmplitude Q hQ s) -
        (1/2 : ℝ) • (temperatureRayAmplitude Q hQ s * Q)) s := by
  let Z (t : ℝ) := partitionFunction (t • Q)
  let E (t : ℝ) := NormedSpace.exp (t • ((-1/2 : ℝ) • Q))
  let A (t : ℝ) := (Real.sqrt (Z t))⁻¹
  let w := ((gibbsWeight (s • Q))*Q).trace.re
  have hZ : 0 < Z s := partitionFunction_pos _ (temperatureRay_hermitian hQ s)
  have hA : HasDerivAt A ((w/(2*Z s)) * A s) s := by
    have h := ((temperatureRayPartition_hasDerivAt Q s).sqrt hZ.ne').inv
      (Real.sqrt_pos.mpr hZ).ne'
    change HasDerivAt A (-((-w)/(2*Real.sqrt (Z s)))/(Real.sqrt (Z s))^2) s at h
    rw [Real.sq_sqrt hZ.le] at h
    convert h using 1
    dsimp [A]
    ring
  have hE : HasDerivAt E ((-1/2 : ℝ) • (E s * Q)) s := by
    simpa only [Matrix.mul_smul] using
      (hasDerivAt_exp_smul_const ((-1/2 : ℝ) • Q) s)
  have hEq (t : ℝ) : temperatureRayAmplitude Q hQ t = A t • E t := by
    unfold temperatureRayAmplitude gibbsSqrt gibbsWeight
    change _ = A t • NormedSpace.exp (t • ((-1/2 : ℝ) • Q))
    rw [smul_smul,smul_smul,←neg_smul]
    congr 2
    ring_nf
  have hm : temperatureRayMean Q hQ s = (Z s)⁻¹ * w := by
    simp [temperatureRayMean,gibbsState,Z,w,Complex.real_smul]
  have hf : temperatureRayAmplitude Q hQ = fun t => A t • E t := funext hEq
  rw [hf,hm]
  change HasDerivAt (fun t => A t • E t) _ s
  have hμ : ((Z s)⁻¹*w/2)*(A s) = w/(2*Z s)*A s := by ring
  have hν : -((1/2 : ℝ)*A s) = A s*(-1/2) := by ring
  convert hA.smul hE using 1
  simp only [Matrix.smul_mul,smul_smul,sub_eq_add_neg,←neg_smul,hμ,hν]
  abel

theorem temperatureRayAmplitude_commute (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (s : ℝ) :
    Commute Q (temperatureRayAmplitude Q hQ s) := by
  unfold temperatureRayAmplitude gibbsSqrt gibbsWeight
  apply Commute.smul_right
  apply Commute.exp_right
  apply Commute.neg_right
  rw [smul_smul]
  exact (Commute.refl Q).smul_right _

def temperatureRayLocalSource (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (s : ℝ) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  let S := temperatureRayAmplitude Q hQ s
  let μ := ((gibbsState (s • Q) (temperatureRay_hermitian hQ s))*B).trace.re
  (-1/4 : ℝ) • (B*S+S*B-(2*μ) • S)

theorem temperatureRayLocalSource_sum {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (s : ℝ) (B : ι → Matrix n n ℂ) :
    (∑ i, temperatureRayLocalSource Q hQ s (B i)) =
      temperatureRayLocalSource Q hQ s (∑ i, B i) := by
  unfold temperatureRayLocalSource
  simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum,Finset.sum_smul]
  rw [←Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem temperatureRayAmplitude_hasDerivAt_source {ι : Type*} [Fintype ι]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (B : ι → Matrix n n ℂ)
    (hB : ∑ i, B i = Q) (s : ℝ) :
    HasDerivAt (temperatureRayAmplitude Q hQ) (∑ i, temperatureRayLocalSource Q hQ s (B i)) s := by
  rw [temperatureRayLocalSource_sum,hB]
  convert temperatureRayAmplitude_hasDerivAt Q hQ s using 1
  dsimp only [temperatureRayLocalSource,temperatureRayMean]
  rw [(temperatureRayAmplitude_commute Q hQ s).eq]
  module

end TFIMCKG
