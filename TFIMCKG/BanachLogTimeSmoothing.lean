module
public import TFIMCKG.LogTimeSmoothing
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

/-! The logarithmic-time smoothing estimate and the endpoint bound in any
unital Banach algebra, before specializing to the CKG superoperator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exp_generator_smoothing (H : A) {B : ℝ} (hB : 0≤B)
    (hreal : ∀s : ℝ,0<s→‖exp ((s:ℂ) • H)‖≤1)
    (hbound : ∀z : ℂ,0≤z.re → ‖exp (z • H)‖≤Real.exp B) {s : ℝ} (hs : 0<s) :
    s*‖exp ((s:ℂ) • H)*H‖≤Real.exp 1*(1+B) := by
  let f := fun z : ℂ=>exp (z • H)
  have hf' (z : ℂ) : HasDerivAt f (f z*H) z := hasDerivAt_exp_smul_const H z
  have hf : Differentiable ℂ f := fun z=>(hf' z).differentiableAt
  have h := norm_deriv_mul_time_of_halfplane hf hB hreal hbound hs
  rwa [(hf' (s:ℂ)).deriv] at h

section
variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]

theorem exp_generator_time_window (H : V) {C s t :ℝ} (hs : 0<s) (hst : s≤t)
    (h : ∀ u>0,u*‖exp (u • H)*H‖≤C) :
    ‖exp (t • H)-exp (s • H)‖≤C/s*(t-s) := by
  let F := fun u : ℝ=>exp (u • H)
  have hd (u : ℝ) (_ : u∈Icc s t) : HasDerivWithinAt F (F u*H) (Icc s t) u :=
    (show HasDerivAt F (F u*H) u from hasDerivAt_exp_smul_const H u).hasDerivWithinAt
  have hb (u : ℝ) (hu : u∈Ico s t) : ‖F u*H‖≤C/s := by
    rw [le_div_iff₀ hs,mul_comm]
    exact (mul_le_mul_of_nonneg_right hu.1 (norm_nonneg _)).trans (h u (hs.trans_le hu.1))
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ⟨hst,le_rfl⟩
end
end TFIMCKG
