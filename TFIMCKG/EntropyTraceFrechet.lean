module
public import TFIMCKG.EntropyTraceWeightedTaylor
public import TFIMCKG.EntropyTraceSquareLogScalar
public import Mathlib.Topology.Algebra.Module.Star

/-! Real Fréchet differentiation of the signed trial entropy trace on its
ambient Hermitian-projection extension. No eigenbasis differentiability
and no lower spectral bound on the trial matrix are used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter Asymptotics
open scoped Topology Matrix BigOperators Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

def entropyTraceHermitianProjection : Matrix n n ℂ→L[ℝ]Matrix n n ℂ :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ (Matrix n n ℂ)+
    (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).toContinuousLinearMap)

omit [Fintype n] [DecidableEq n] in
theorem entropyTraceHermitianProjection_apply (Y : Matrix n n ℂ) :
    entropyTraceHermitianProjection Y=(1/2:ℝ) • (Y+Yᴴ) := rfl

omit [Fintype n] [DecidableEq n] in
theorem entropyTraceHermitianProjection_isHermitian (Y : Matrix n n ℂ) :
    (entropyTraceHermitianProjection Y).IsHermitian := by
  rw [entropyTraceHermitianProjection_apply]
  change ((1/2:ℝ) • (Y+Yᴴ))ᴴ=(1/2:ℝ) • (Y+Yᴴ)
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]

omit [Fintype n] [DecidableEq n] in
theorem entropyTraceHermitianProjection_self {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    entropyTraceHermitianProjection Y=Y := by
  rw [entropyTraceHermitianProjection_apply,hY.eq,←two_smul ℝ Y,smul_smul]
  norm_num

def entropyTraceFrechetMap (A : Matrix n n ℂ) : Matrix n n ℂ→L[ℝ]ℝ :=
  (RCLike.reCLM (K:=ℂ)).comp (
    (((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ A)).toContinuousLinearMap.restrictScalars ℝ).comp
      entropyTraceHermitianProjection)

theorem entropyTraceFrechetMap_apply (A Y : Matrix n n ℂ) :
    entropyTraceFrechetMap A Y=((entropyTraceHermitianProjection Y)*A).trace.re := rfl

set_option maxHeartbeats 800000 in
theorem entropyTrace_hasFDerivAt [Nonempty n] (f f' : ℝ→ℝ)
    (hD : ∀x,HasDerivAt f (f' x) x) (hC : Continuous f') (B₀ : Matrix n n ℂ) :
    HasFDerivAt (fun X : Matrix n n ℂ=>(cfc f (entropyTraceHermitianProjection X)).trace.re)
      (entropyTraceFrechetMap (cfc f' (entropyTraceHermitianProjection B₀))) B₀ := by
  let P : Matrix n n ℂ→L[ℝ]Matrix n n ℂ := entropyTraceHermitianProjection
  let e := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  let ev := (e.toContinuousLinearMap.restrictScalars ℝ).comp P
  let N := ‖ev‖+1
  let R := ‖P‖*(‖B₀‖+1)+1
  let d := (1+(Fintype.card n:ℝ))/2
  have hN : 0<N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  have hd : 0<d := by unfold d; positivity
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  let η := ε/(2*d*N)
  have hη : 0<η := by unfold η; positivity
  obtain ⟨C,hCp,hTaylor⟩ := entropyTrace_overlap_taylor_bound (n:=n) f f' hD hC (-R) R η hη
  let δ := min 1 (ε/(2*(C+1)*N^2))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds B₀ hδ] with X hX
  have hx : ‖X-B₀‖<δ := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hX
  have hx1 : ‖X-B₀‖≤1 := hx.le.trans (min_le_left _ _)
  have hA (Z : Matrix n n ℂ) (hZ : ‖Z‖≤‖B₀‖+1) :
      ∀i,(entropyTraceHermitianProjection_isHermitian Z).eigenvalues i∈Icc (-R) R := by
    intro i
    have hs := spectrum.norm_le_norm_of_mem
      ((entropyTraceHermitianProjection_isHermitian Z).eigenvalues_mem_spectrum_real i)
    change ‖(entropyTraceHermitianProjection_isHermitian Z).eigenvalues i‖≤‖P Z‖ at hs
    have hz := (P.le_opNorm Z).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg P))
    apply abs_le.mp
    exact (by simpa only [Real.norm_eq_abs] using hs.trans (hz.trans (by unfold R; linarith)))
  have hXn : ‖X‖≤‖B₀‖+1 := calc
    _ = ‖(X-B₀)+B₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖X-B₀‖+‖B₀‖ := norm_add_le ..
    _ ≤ _ := by linarith only [hx1]
  have hB₀n : ‖B₀‖≤‖B₀‖+1 := by linarith
  let r := ‖gaussianVectorizeEquiv n (P X-P B₀)‖
  have hr : r≤N*‖X-B₀‖ := by
    have hh := ev.le_opNorm (X-B₀)
    change ‖gaussianVectorizeEquiv n (P (X-B₀))‖≤_ at hh
    rw [map_sub] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by unfold N;linarith) (norm_nonneg _))
  have hrₙ : 0≤r := norm_nonneg _
  have hh := hTaylor (P X) (P B₀) (entropyTraceHermitianProjection_isHermitian X)
    (entropyTraceHermitianProjection_isHermitian B₀) (hA X hXn) (hA B₀ hB₀n)
  change |(cfc f (P X)).trace.re-(cfc f (P B₀)).trace.re-
      ((P X-P B₀)*cfc f' (P B₀)).trace.re|≤η*d*r+C*r^2 at hh
  rw [Real.norm_eq_abs,entropyTraceFrechetMap_apply,show entropyTraceHermitianProjection (X-B₀)=P X-P B₀ from P.map_sub ..]
  apply hh.trans
  have hSmall : ‖X-B₀‖≤ε/(2*(C+1)*N^2) := hx.le.trans (min_le_right _ _)
  have hDen : 0<2*(C+1)*N^2 := by positivity
  have hQuad : C*r^2≤(ε/2)*‖X-B₀‖ := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrₙ hr 2) hCp).trans
    have hsmall := (le_div_iff₀ hDen).mp hSmall
    have hmore := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (X-B₀))
    have hp := mul_nonneg (sq_nonneg N) (sq_nonneg ‖X-B₀‖)
    nlinarith only [hmore,hp]
  have hLin : η*d*r≤(ε/2)*‖X-B₀‖ := by
    apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
    unfold η
    field_simp [hd.ne',hN.ne']
  linarith only [hLin,hQuad]

theorem entropyTrace_squareLog_hasFDerivAt [Nonempty n] (Y : Matrix n n ℂ) :
    HasFDerivAt (fun X : Matrix n n ℂ=>(cfc entropyTraceSquareLog (entropyTraceHermitianProjection X)).trace.re)
      (entropyTraceFrechetMap (cfc entropyTraceSquareLogD (entropyTraceHermitianProjection Y))) Y :=
  entropyTrace_hasFDerivAt _ _ entropyTraceSquareLog_hasDeriv entropyTraceSquareLogD_continuous Y

/-- The signed projection trace is the literal trial term of square-root
relative entropy. Finite-spectrum composition never asks that log be
continuous across zero on all of ℝ. -/
theorem entropyTrace_cfc_squareLog_eq {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    cfc entropyTraceSquareLog Y=(Y*Y)*cfc Real.log (Y*Y) := by
  let sq : ℝ→ℝ := fun x=>x*x
  have hfin : (spectrum ℝ Y).Finite := by
    rw [hY.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hsq : Continuous sq := continuous_id.mul continuous_id
  have hg : ContinuousOn Real.log (sq '' spectrum ℝ Y) := (hfin.image sq).continuousOn _
  have hG : ContinuousOn (Real.log ∘ sq) (spectrum ℝ Y) := hfin.continuousOn _
  have he : cfc sq Y=Y*Y := by
    unfold sq
    rw [cfc_mul (fun t : ℝ=>t) (fun t : ℝ=>t),cfc_id' ℝ Y hY.isSelfAdjoint]
  have hh : entropyTraceSquareLog=(fun x=>sq x*(Real.log ∘ sq) x) := by
    funext x
    simp only [entropyTraceSquareLog,sq,pow_two,Function.comp_def]
  have hcomp : cfc (Real.log ∘ sq) Y=cfc Real.log (cfc sq Y) :=
    cfc_comp' Real.log sq Y hg hsq.continuousOn hY.isSelfAdjoint
  rw [hh,cfc_mul sq (Real.log ∘ sq) Y hsq.continuousOn hG,hcomp,he]

end TFIMCKG
