module
public import TFIMCKG.ExteriorFarHeatCommutator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Commutator control for the exact gradient Gram architecture in
Lemma 5.2. Self-adjointness of the central test, valid for D_i, lets
one use the same history commutator for the gradient and its adjoint.
No number of labels or Hilbert space dimension enters the integral. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n α : Type*} [Fintype n] [DecidableEq n]

def exteriorFarMatrixComm (O A : Matrix n n ℂ) : Matrix n n ℂ := O*A-A*O

theorem exterior_far_comm_gram_le (O K : Matrix n n ℂ) (hO : O.IsHermitian) :
    ‖exteriorFarMatrixComm O (Kᴴ*K)‖≤2*‖K‖*‖exteriorFarMatrixComm O K‖ := by
  have hadj : exteriorFarMatrixComm O Kᴴ=-(exteriorFarMatrixComm O K)ᴴ := by
    simp only [exteriorFarMatrixComm,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hO.eq]
    abel
  have he : exteriorFarMatrixComm O (Kᴴ*K)=
      exteriorFarMatrixComm O Kᴴ*K+Kᴴ*exteriorFarMatrixComm O K := by
    unfold exteriorFarMatrixComm
    noncomm_ring
  rw [he]
  calc
    _ ≤ ‖exteriorFarMatrixComm O Kᴴ*K‖+‖Kᴴ*exteriorFarMatrixComm O K‖ := norm_add_le ..
    _ ≤ ‖exteriorFarMatrixComm O Kᴴ‖*‖K‖+‖Kᴴ‖*‖exteriorFarMatrixComm O K‖ :=
      add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ = _ := by rw [hadj,norm_neg,Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]; ring

/-- Commuting the fixed test through a Bochner integral charges its
commutator, not the integral norm multiplied by the test norm. -/
theorem exterior_far_comm_integral_le [MeasurableSpace α] (μ : Measure α)
    (O : Matrix n n ℂ) (F : α→Matrix n n ℂ) (b : α→ℝ)
    (hF : Integrable F μ) (hb : Integrable b μ)
    (h : ∀ᵐx ∂μ,‖exteriorFarMatrixComm O (F x)‖≤b x) :
    ‖exteriorFarMatrixComm O (∫ x,F x ∂μ)‖≤∫ x,b x ∂μ := by
  let C : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
    ((LinearMap.mulLeft ℂ O)-(LinearMap.mulRight ℂ O)).toContinuousLinearMap
  change ‖C (∫ x,F x ∂μ)‖≤_
  have hComm : (∫ x,C (F x) ∂μ)=C (∫ x,F x ∂μ) :=
    (C.restrictScalars ℝ).integral_comp_comm hF
  rw [←hComm]
  exact norm_integral_le_of_norm_le hb h

theorem exterior_far_comm_weighted_gram_integral_le [MeasurableSpace α] (μ : Measure α)
    (O : Matrix n n ℂ) (hO : O.IsHermitian) (w a b : α→ℝ) (K : α→Matrix n n ℂ)
    (hw : ∀ᵐx ∂μ,0≤w x) (ha : ∀ᵐx ∂μ,‖K x‖≤a x)
    (hb : ∀ᵐx ∂μ,‖exteriorFarMatrixComm O (K x)‖≤b x)
    (hK : Integrable (fun x=>w x • ((K x)ᴴ*K x)) μ)
    (hM : Integrable (fun x=>2*w x*a x*b x) μ) :
    ‖exteriorFarMatrixComm O (∫ x,w x • ((K x)ᴴ*K x) ∂μ)‖ ≤
      ∫ x,2*w x*a x*b x ∂μ := by
  apply exterior_far_comm_integral_le μ O _ _ hK hM
  filter_upwards [hw,ha,hb] with x hx hax hbx
  have he : exteriorFarMatrixComm O (w x • ((K x)ᴴ*K x)) =
      w x • exteriorFarMatrixComm O ((K x)ᴴ*K x) := by
    simp only [exteriorFarMatrixComm,mul_smul_comm,smul_mul_assoc,smul_sub]
  have ha₀ : 0≤a x := (norm_nonneg _).trans hax
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
  calc
    _ ≤ w x*(2*‖K x‖*‖exteriorFarMatrixComm O (K x)‖) :=
      mul_le_mul_of_nonneg_left (exterior_far_comm_gram_le O (K x) hO) hx
    _ ≤ w x*(2*a x*b x) := by gcongr <;> positivity
    _ = _ := by ring

end TFIMCKG
