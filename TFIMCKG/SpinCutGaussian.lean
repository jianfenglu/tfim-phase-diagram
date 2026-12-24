module
public import TFIMCKG.GaussianCutFilter
public import TFIMCKG.SpinCutNorms
public import TFIMCKG.GaussianParentGram

/-! Local Gaussian parent comparison for the three physical TFIM proposals. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- On either lattice boundary, a volume-uniform real-time estimate for
the three actual Pauli evolutions proves the exact cut-form estimate.
The displayed prefactor is independent of the volume and of the cut. -/
theorem tfim_gaussianParent_site_cut_of_realTime
    (L : ℕ) (b : Boundary) (K g : ℝ) (S : Finset (Site L)) (i : Site L)
    (Y : SpinCutMatrix (Site L)) {D x ν : ℝ} (hD : 0 ≤ D) (hν : 0 ≤ ν)
    (hcut : ∀ a : Fin 3, ∀ u : ℝ,
      ‖heisenbergTime (hamiltonian L b K g) (pauliProposals L (i,a)) u -
       heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) (pauliProposals L (i,a)) u‖ ≤
         D * min 1 (Real.exp (-x + ν * |u|))) :
    let H := hamiltonian L b K g
    let J := spinInteriorHamiltonian (bonds L b) S K g
    let p (a : Fin 3) := pauliProposals L (i,a)
    let θ := Real.pi / (Real.pi + ν)
    let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
    let C := ‖(gaussianNormalization : ℂ)‖ * D *
      ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)
    |gaussianParentForm H p Y - gaussianParentForm J p Y| ≤
      (6 * B * C * gaussianHSNormSq Y) *
        (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
        ((∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) *
          Real.exp (-θ * x)) := by
  intro H J p θ B C
  let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
  let T := (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) * Real.exp (-θ * x)
  let M := (2 * B * C * gaussianHSNormSq Y) * F * T
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hF : 0 ≤ F := integral_nonneg fun _ => mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0 ≤ T := mul_nonneg (integral_nonneg fun _ => by positivity) (Real.exp_pos _).le
  have hpt (a : Fin 3) :
      |gaussianParentProposalForm H (p a) Y - gaussianParentProposalForm J (p a) Y| ≤ M := by
    have hh := (gaussianParent_cut_of_realTime (hamiltonian_isHermitian L b K g)
      (isHermitian_spinInteriorHamiltonian (bonds L b) S K g) (p a) Y hD hν (hcut a)).2
    let Ba := (‖(gaussianNormalization : ℂ)‖ * ‖p a‖) * ∫ t : ℝ, Real.exp (-t^2)
    have hBa : Ba ≤ B := by
      dsimp [Ba, B]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (norm_pauliProposals_spectral_le L i a))
        (integral_nonneg fun _ => (Real.exp_pos _).le)
    change _ ≤ (2 * Ba * C * gaussianHSNormSq Y) * F * T at hh
    exact hh.trans (by
      dsimp only [M]
      gcongr
      exact gaussianHSNormSq_nonneg Y)
  unfold gaussianParentForm
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin 3, |gaussianParentProposalForm H (p a) Y -
      gaussianParentProposalForm J (p a) Y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, M := Finset.sum_le_sum fun a _ => hpt a
    _ = _ := by
      change _ = (6 * B * C * gaussianHSNormSq Y) * F * T
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [M]
      ring

end TFIMCKG
