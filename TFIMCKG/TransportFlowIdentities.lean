module
public import TFIMCKG.TransportTelescope
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue

/-! Algebraic uniqueness identities for a differentiable
anti-self-adjoint purification transport flow. -/
@[expose] public noncomputable section
namespace TFIMCKG

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] [ContinuousStar A]

theorem transportFlow_left_isometry (U T : ℝ → A)
    (hT : ∀ t, star (T t) = -T t)
    (hU : ∀ t, HasDerivAt U (T t * U t) t)
    (h₀ : U 0 = 1) (t : ℝ) :
    star (U t) * U t = 1 := by
  let F (s : ℝ) := star (U s) * U s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have h := ((hU s).star).mul (hU s)
    have he : star (T s * U s) * U s + star (U s) * (T s * U s) = 0 := by
      rw [star_mul,hT]
      noncomm_ring
    exact he ▸ h
  have hs := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  change star (U t) * U t = star (U 0) * U 0 at hs
  simpa [h₀] using hs

/-- Multiplying a second solution by the adjoint flow makes a constant.
For square matrices the other unitary identity follows from the first. -/
theorem transportFlow_pullback_const (U T ψ : ℝ → A)
    (hT : ∀ t, star (T t) = -T t)
    (hU : ∀ t, HasDerivAt U (T t * U t) t)
    (hψ : ∀ t, HasDerivAt ψ (T t * ψ t) t)
    (h₀ : U 0 = 1) (t : ℝ) : star (U t) * ψ t = ψ 0 := by
  let F (s : ℝ) := star (U s) * ψ s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have h := ((hU s).star).mul (hψ s)
    have he : star (T s * U s) * ψ s + star (U s) * (T s * ψ s) = 0 := by
      rw [star_mul,hT]
      noncomm_ring
    exact he ▸ h
  have h := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  change star (U t) * ψ t = star (U 0) * ψ 0 at h
  simpa [h₀] using h

theorem transportFlow_tracks (U T ψ : ℝ → A)
    (hT : ∀ t, star (T t) = -T t)
    (hU : ∀ t, HasDerivAt U (T t * U t) t)
    (hψ : ∀ t, HasDerivAt ψ (T t * ψ t) t)
    (h₀ : U 0 = 1) (hRight : ∀ t, U t * star (U t) = 1) (t : ℝ) :
    U t * ψ 0 = ψ t := by
  rw [← transportFlow_pullback_const U T ψ hT hU hψ h₀ t,←mul_assoc,hRight,one_mul]

end
end TFIMCKG
