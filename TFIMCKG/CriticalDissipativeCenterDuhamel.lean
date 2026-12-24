module
public import TFIMCKG.CriticalDissipativeVolterra
import all TFIMCKG.CriticalDissipativeVolterra

/-! Compare exact full and center-restricted dynamics on one input.
Only the omitted generator acting on the evolving local observable
is charged. A large full-generator norm is never taken. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set NormedSpace
open scoped Classical Topology BigOperators

section Banach
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem criticalDissipativeCenterDuhamel_on
    (D R : E→L[ℂ]E) (A : E) (t C : ℝ) (ht : 0≤t)
    (hR : ∀ u : ℝ,0≤u → ‖exp (u•R)‖≤1)
    (hAction : ∀u∈Icc 0 t,‖(D-R) (exp (u•D) A)‖≤C) :
    ‖exp (t•D) A-exp (t•R) A‖≤t*C := by
  let f (u : ℝ) := (exp ((t-u) • R)) (exp (u•D) A)
  have hd (u : ℝ) : HasDerivAt f (exp ((t-u)•R) ((D-R) (exp (u•D) A))) u := by
    have h := criticalDissipativeVolterra_path_deriv D R 1 (Commute.one_left R) A t u
    simpa only [mul_one,mul_apply_eq_comp] using h
  have hBound (u : ℝ) (hu : u∈Ico 0 t) :
      ‖exp ((t-u)•R) ((D-R) (exp (u•D) A))‖≤C := by
    have h := mul_le_mul_of_nonneg_right (hR (t-u) (sub_nonneg.mpr hu.2.le))
      (norm_nonneg ((D-R) (exp (u•D) A)))
    have hk : ‖exp ((t-u)•R)‖*‖(D-R) (exp (u•D) A)‖≤‖(D-R) (exp (u•D) A)‖ := by
      simpa only [one_mul] using h
    exact ((exp (((t-u):ℝ)•R)).le_opNorm _).trans (hk.trans (hAction u ⟨hu.1,hu.2.le⟩))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u∈Icc 0 t)=>(hd u).hasDerivWithinAt) hBound t ⟨ht,le_rfl⟩
  simpa [f,mul_comm] using h

theorem criticalDissipativeCenterDuhamel_shells
    (D R : E→L[ℂ]E) (A : E) (S : Finset α) (Δ M : α→(E→L[ℂ]E))
    (C : α→ℝ) (t κ : ℝ) (ht : 0≤t) (hκ : 0≤κ)
    (hR : ∀ u : ℝ,0≤u → ‖exp (u•R)‖≤1)
    (hSplit : D-R=-(∑ j∈S,Δ j))
    (hFac : ∀j∈S,Δ j*M j=Δ j)
    (hProp : ∀ j∈S,∀u,0≤u → ‖M j (exp (u•D) A)‖≤C j*Real.exp (κ*u)) :
    ‖exp (t•R) A-exp (t•D) A‖≤t*((∑ j∈S,‖Δ j‖*C j)*Real.exp (κ*t)) := by
  rw [norm_sub_rev]
  apply criticalDissipativeCenterDuhamel_on D R A t _ ht hR
  intro u hu
  rw [hSplit,neg_apply,norm_neg,sum_apply]
  have hc (j : α) (hj : j∈S) : 0≤C j := by
    have h := (norm_nonneg _).trans (hProp j hj 0 le_rfl)
    simpa using h
  calc
    _ ≤ ∑ j∈S,‖Δ j (exp (u•D) A)‖ := norm_sum_le _ _
    _ ≤ ∑ j∈S,(‖Δ j‖*C j)*Real.exp (κ*t) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := DFunLike.congr_fun (hFac j hj) (exp (u•D) A)
      change Δ j (M j (exp (u•D) A))=Δ j (exp (u•D) A) at h
      rw [←h]
      have huE : Real.exp (κ*u)≤Real.exp (κ*t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hκ)
      calc
        _ ≤ ‖Δ j‖*‖M j (exp (u•D) A)‖ := (Δ j).le_opNorm _
        _ ≤ ‖Δ j‖*(C j*Real.exp (κ*u)) :=
          mul_le_mul_of_nonneg_left (hProp j hj u hu.1) (norm_nonneg _)
        _ ≤ ‖Δ j‖*(C j*Real.exp (κ*t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huE (hc j hj)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := (Finset.sum_mul _ _ _).symm

end Banach
end TFIMCKG
