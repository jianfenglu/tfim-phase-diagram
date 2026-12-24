module
public import TFIMCKG.CompressedLowEnergyProjection
public import TFIMCKG.ExteriorVariationalFlow
import all TFIMCKG.EntropyFinite

/-! The entropy difference of competitors with a common compressed
exterior is invariant under any physical exterior change of reference
Hamiltonian, including terms coupling the physical exterior and idle
reference. The actual normalized Gibbs partition functions cancel. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {s m : Type*} [Fintype s] [DecidableEq s]
  [Fintype m] [DecidableEq m] [Nonempty m]

theorem exterior_regional_entropy_difference_shift
    (D W : Finset s) (ρ τ : FaithfulDensityMatrix (SpinConfig D×m))
    (hρτ : compressedMomentsMatch D W ρ τ)
    {Q V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ}
    (hQ : Q.IsHermitian) (hV : V.IsHermitian) (hVS : compressedExterior D W V) :
    umegakiEntropy ρ (gibbsDensity (Q+V) (hQ.add hV))-
      umegakiEntropy τ (gibbsDensity (Q+V) (hQ.add hV)) =
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ) := by
  have h := hρτ V hV hVS
  simp only [sub_mul,Matrix.trace_sub,Complex.sub_re] at h
  simp only [umegakiEntropy_gibbsDensity, mul_add, Matrix.trace_add,Complex.add_re]
  linarith only [h]

theorem exterior_regional_static_shift_of_energy_le
    (D W : Finset s) {Q V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ}
    (hQ : Q.IsHermitian) (hV : V.IsHermitian) (hVS : compressedExterior D W V)
    (E F : FaithfulDensityMatrix (SpinConfig D×m)→ℝ) (c : ℝ)
    (h41 : compressedStaticFourOne D W hQ E c) (hEF : ∀ ρ,E ρ≤F ρ) :
    compressedStaticFourOne D W (hQ.add hV) F c := by
  intro ρ τ hρτ η hη hη₁
  have h := h41 ρ τ hρτ η hη hη₁
  change _ ≤ η+Real.exp (c*(1+(W.card:ℝ)+Real.log (1/η))^2)*Real.sqrt (F ρ)
  rw [exterior_regional_entropy_difference_shift D W ρ τ hρτ hQ hV hVS]
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hEF ρ)) (Real.exp_nonneg _)) _)

/-- Pay a finite cut perturbation at the actual accuracy of the selected
late-time window. This is a one-accuracy theorem: the required suppression
is quadratic in \(1+|W|+\log(1/η)\), not uniform all the way to η=0 at
fixed cut width. -/
theorem exterior_regional_static_shift_at_accuracy
    (D W : Finset s) {Q V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ}
    (hQ : Q.IsHermitian) (hV : V.IsHermitian) (hVS : compressedExterior D W V)
    (E F : FaithfulDensityMatrix (SpinConfig D×m)→ℝ) (c : ℝ)
    (h41 : compressedStaticFourOne D W hQ E c) (ρ τ : FaithfulDensityMatrix (SpinConfig D×m))
    (hρτ : compressedMomentsMatch D W ρ τ) (η Δ : ℝ)
    (hη : 0<η) (hη₁ : η<1/2) (hF : 0≤F ρ) (hΔ : 0≤Δ) (hEF : E ρ≤F ρ+Δ) :
    let K := Real.exp (c*(1+(W.card:ℝ)+Real.log (1/(η/2)))^2)
    K*Real.sqrt Δ≤η/2 →
    umegakiEntropy ρ (gibbsDensity (Q+V) (hQ.add hV))-
      umegakiEntropy τ (gibbsDensity (Q+V) (hQ.add hV))≤η+K*Real.sqrt (F ρ) := by
  intro K hcut
  have h := h41 ρ τ hρτ (η/2) (by positivity) (by linarith only [hη₁])
  change umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
    η/2+K*Real.sqrt (E ρ) at h
  rw [exterior_regional_entropy_difference_shift D W ρ τ hρτ hQ hV hVS]
  have hr : Real.sqrt (F ρ+Δ)≤Real.sqrt (F ρ)+Real.sqrt Δ := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hF,Real.sq_sqrt hΔ,
      mul_nonneg (Real.sqrt_nonneg (F ρ)) (Real.sqrt_nonneg Δ)]
  have hroot : Real.sqrt (E ρ)≤Real.sqrt (F ρ)+Real.sqrt Δ :=
    (Real.sqrt_le_sqrt hEF).trans hr
  have hK : 0≤K := Real.exp_nonneg _
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hroot hK) _).trans
    (by rw [mul_add] <;> linarith only [hcut]))

end TFIMCKG
