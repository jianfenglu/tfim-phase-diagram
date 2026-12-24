module
public import TFIMCKG.ExteriorRegionalEntropyBoundary
public import TFIMCKG.ExteriorHeatCross
public import TFIMCKG.GaussianHalfPlaneContraction
import all TFIMCKG.EntropyFinite

/-! The actual matrix strip interpolant used in the finite-step
entropy-to-square-root-energy estimate. All Gibbs scalar normalizations
cancel, so only the physical Hamiltonian and the input log occur. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def regionalEntropyStrip (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ)
    (ρ : FaithfulDensityMatrix n) (z : ℂ) : ℂ :=
  let D := matrixLog ρ.matrix ρ.posDef
  let W := (1/2:ℂ) • Q
  let A := NormedSpace.exp (z • D)
  let B := NormedSpace.exp (z • W)
  let C := NormedSpace.exp (z • (-W))
  let G := NormedSpace.exp (z • (-D))
  (A*B*T (C*ρ.matrix*G*C)*B).trace

@[simp] theorem regional_entropy_strip_zero (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    regionalEntropyStrip Q T ρ 0=(T ρ.matrix).trace := by
  simp [regionalEntropyStrip]

theorem regional_entropy_strip_differentiable (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    Differentiable ℂ (regionalEntropyStrip Q T ρ) := by
  let W := (1/2:ℂ) • Q
  let D := matrixLog ρ.matrix ρ.posDef
  let tr := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have h (A : Matrix n n ℂ) : Differentiable ℂ (fun z : ℂ=>NormedSpace.exp (z • A)) :=
    fun z=>(hasDerivAt_exp_smul_const A z).differentiableAt
  change Differentiable ℂ (fun z : ℂ=>tr (NormedSpace.exp (z • D)*NormedSpace.exp (z • W)*
    T (NormedSpace.exp (z • (-W))*ρ.matrix*NormedSpace.exp (z • (-D))*
      NormedSpace.exp (z • (-W)))*NormedSpace.exp (z • W)))
  exact tr.differentiable.comp (((h D).mul (h W)).mul
    (T.differentiable.comp ((((h (-W)).mul_const ρ.matrix).mul (h (-D))).mul (h (-W)))) |>.mul (h W))

set_option maxHeartbeats 1200000 in
theorem regional_entropy_strip_hasDerivAt_zero (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (hT : ∀ X,(T X).trace=X.trace)
    (ρ : FaithfulDensityMatrix n) :
    HasDerivAt (regionalEntropyStrip Q T ρ)
      (((T ρ.matrix-ρ.matrix)*(matrixLog ρ.matrix ρ.posDef+Q)).trace) (0:ℂ) := by
  let W := (1/2:ℂ) • Q
  let D := matrixLog ρ.matrix ρ.posDef
  let tr := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have h (A : Matrix n n ℂ) : HasDerivAt (fun z : ℂ=>NormedSpace.exp (z • A)) A 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const A (0:ℂ)
  have hC := (((h (-W)).mul_const ρ.matrix).mul (h (-D))).mul (h (-W))
  have hI := T.hasFDerivAt.comp_hasDerivAt (0:ℂ) hC
  have hU := ((((h D).mul (h W)).mul hI).mul (h W))
  have hdd := tr.hasFDerivAt.comp_hasDerivAt (0:ℂ) hU
  refine hdd.congr_deriv ?_
  change _ = ((T ρ.matrix-ρ.matrix)*(D+Q)).trace
  simp only [Function.comp_apply,Pi.mul_apply,zero_smul,NormedSpace.exp_zero,one_mul,mul_one]
  change ((D+W)*(T ρ.matrix)+T ((-W)*ρ.matrix+ρ.matrix*(-D)+ρ.matrix*(-W))+
    (T ρ.matrix)*W).trace=((T ρ.matrix-ρ.matrix)*(D+Q)).trace
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,Matrix.trace_sub,sub_mul,hT]
  have hWW : W+W=Q := by unfold W; rw [←add_smul]; norm_num
  have hcyc (X Y : Matrix n n ℂ) : (X*Y).trace=(Y*X).trace := Matrix.trace_mul_comm X Y
  have hm (X : Matrix n n ℂ) : (X*W).trace+(X*W).trace=(X*Q).trace := by
    rw [←Matrix.trace_add,←mul_add,hWW]
  simp only [neg_mul,mul_neg,Matrix.trace_neg]
  rw [hcyc D (T ρ.matrix),hcyc W (T ρ.matrix),hcyc W ρ.matrix]
  linear_combination hm (T ρ.matrix)-hm ρ.matrix

set_option backward.isDefEq.respectTransparency false in
/-- Abstract final step once the actual CP contrast has been bounded on
the strip and identified at the square-root midpoint. -/
theorem regional_entropy_strip_finite_step (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (hT : ∀ X,(T X).trace=X.trace)
    (ρ : FaithfulDensityMatrix n) (a : ℝ)
    (hmid : regionalEntropyStrip Q T ρ (1/2:ℂ)=(a:ℂ))
    (hb : ∀ z∈Metric.ball (1/2:ℂ) (1/2:ℝ),‖regionalEntropyStrip Q T ρ z‖≤1) :
    1-a≤-(((T ρ.matrix-ρ.matrix)*(matrixLog ρ.matrix ρ.posDef+Q)).trace.re) := by
  let f := regionalEntropyStrip Q T ρ
  let g (z : ℂ) := 1-f z
  let d := (((T ρ.matrix-ρ.matrix)*(matrixLog ρ.matrix ρ.posDef+Q)).trace)
  have h0 : g 0=0 := by simp only [g,f,regional_entropy_strip_zero,hT,ρ.trace_one,sub_self]
  have hm : g (1/2:ℂ)=((1-a:ℝ):ℂ) := by
    unfold g f
    rw [hmid,Complex.ofReal_sub,Complex.ofReal_one]
  have hp (z : ℂ) (hz : z∈Metric.ball (1/2:ℂ) (1/2:ℝ)) : 0≤(g z).re := by
    change 0≤1-(f z).re
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb z hz))
  have hA : 0≤1-a := by
    have hh := hp (1/2:ℂ) (Metric.mem_ball_self (by norm_num))
    rwa [hm,Complex.ofReal_re] at hh
  have hCd : HasDerivAt g (-d) (0:ℂ) :=
    (regional_entropy_strip_hasDerivAt_zero Q T hT ρ).const_sub 1
  have hco := Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have hRd := (hCd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (f:=(Complex.ofRealCLM:ℝ→ℂ)) (0:ℝ) hco
  have hr : HasDerivAt (fun x : ℝ=>g (x:ℂ)) (-d) 0 := by
    change HasDerivAt (g ∘ (Complex.ofRealCLM:ℝ→ℂ)) (-d) 0
    refine hRd.congr_deriv ?_
    change (Complex.ofRealCLM (1:ℝ)) • (-d) = -d
    rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul]
  have hg : Differentiable ℂ g := (differentiable_const (1:ℂ)).sub
    (regional_entropy_strip_differentiable Q T ρ)
  simpa only [Complex.neg_re] using regional_positive_half_disk_midpoint_le_deriv
    g (1-a) (-d) hA hm h0 hg.differentiableOn hp hr

end TFIMCKG
