module
public import TFIMCKG.GaussianCutOperatorNorm
public import TFIMCKG.SpinCutPropagation

/-! Exponential spatial cut error for the literal Gaussian CKG parent on
both physical two-dimensional TFIM lattices. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped BigOperators Matrix InnerProductSpace

/-- The exact doubled CKG parent term of one site, with all three original
Pauli proposals and the original rate normalization. -/
def tfimSiteParent (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :=
  (-gaussianVectorGenerator (hamiltonian_isHermitian L b K g)
    (fun a : Fin 3 => pauliProposals L (i,a))).toContinuousLinearMap

/-- The exact same Gaussian construction with the physical ball Hamiltonian. -/
def tfimSiteCutParent (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) (r : ℕ) :=
  (-gaussianVectorGenerator (isHermitian_spinInteriorHamiltonian
      (bonds L b) (spinLightConeBall b i r) K g)
    (fun a : Fin 3 => pauliProposals L (i,a))).toContinuousLinearMap

/-- Equation (10), exponential closeness part, in the literal operator norm
on the doubled Hilbert space. The constants are uniform in both boundary
conventions, the lattice size, the site, and the cut radius. -/
theorem tfimSiteParent_cut_norm_exp (K g : ℝ) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r : ℕ), 0 < r →
        ‖tfimSiteParent L b K g i - tfimSiteCutParent L b K g i r‖ ≤
          C * Real.exp (-a * (r : ℝ)) := by
  let M := max |K| |g|
  let D := 2 + 10 * M
  let ν := 1 + 20 * M * Real.exp 1
  let a := Real.pi / (Real.pi + ν)
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D *
    ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)
  let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
  let T := ∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - a * ν) * |v|)
  let C := 6 * B * C₀ * F * T * Real.exp a
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have ha : 0 < a := div_pos Real.pi_pos (add_pos_of_pos_of_nonneg Real.pi_pos hν)
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hF : 0 ≤ F := integral_nonneg fun _ => mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg fun _ => by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, a, hC, ha, ?_⟩
  intro L b i r hr
  let p (k : Fin 3) := pauliProposals L (i,k)
  let H := hamiltonian L b K g
  let Q := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  let hH : H.IsHermitian := hamiltonian_isHermitian L b K g
  let hQ : Q.IsHermitian := isHermitian_spinInteriorHamiltonian (bonds L b)
    (spinLightConeBall b i r) K g
  let d := C * Real.exp (-a * (r : ℝ))
  have hform (Y : SpinCutMatrix (Site L)) :
      |gaussianParentForm H p Y - gaussianParentForm Q p Y| ≤ d * gaussianHSNormSq Y := by
    have h := tfim_gaussianParent_site_cut_of_realTime L b K g (spinLightConeBall b i r)
      i Y hD hν (fun k t => tfim_pauli_realTimeCut_ball L b K g i r hr k t)
    change _ ≤ (6 * B * C₀ * gaussianHSNormSq Y) * F *
      (T * Real.exp (-a * ((r:ℝ)-1))) at h
    have he : Real.exp (-a * ((r:ℝ)-1)) = Real.exp a * Real.exp (-a * (r:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    exact h.trans_eq (by dsimp [d, C]; ring)
  have h := gaussianVectorGenerator_norm_sub_of_parent hH hQ p
    (fun j => pauliProposals_isHermitian L (i,j)) (mul_nonneg hC (Real.exp_pos _).le) hform
  change ‖tfimSiteParent L b K g i - tfimSiteCutParent L b K g i r‖ ≤ d
  simp only [tfimSiteParent, tfimSiteCutParent, map_neg, neg_sub_neg]
  rw [norm_sub_rev]
  simpa only [map_sub] using h


/-- Remaining norm and positivity conclusions of (10), again uniform in
volume and boundary convention. -/
theorem tfimSiteParent_uniform_size_cut_pos :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) (r : ℕ),
      (‖tfimSiteParent L b K g i‖ + ‖tfimSiteCutParent L b K g i r‖ ≤ C) ∧
      ∀ Y, 0 ≤ (inner ℂ Y (tfimSiteCutParent L b K g i r Y)).re := by
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
  let T := ∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|)
  have hF : 0 ≤ F := integral_nonneg fun _ => mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg fun _ => by positivity
  refine ⟨6 * B^2 * F * T, by positivity, ?_⟩
  intro L b K g i r
  let p (k : Fin 3) := pauliProposals L (i,k)
  have hp (a : Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L (i,a)
  have hu (a : Fin 3) := norm_pauliProposals_spectral_le L i a
  have h₁ := gaussianParentOperator_norm_and_pos (hamiltonian_isHermitian L b K g) p hp hu
  have h₂ := gaussianParentOperator_norm_and_pos
    (isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g) p hp hu
  refine ⟨?_, h₂.2⟩
  have hC : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by norm_num
  have h₁' : ‖tfimSiteParent L b K g i‖ ≤ 3 * B^2 * F * T := by
    rw [← hC]
    exact h₁.1
  have h₂' : ‖tfimSiteCutParent L b K g i r‖ ≤ 3 * B^2 * F * T := by
    rw [← hC]
    exact h₂.1
  linarith


/-- Each site term, not just the sum, kills the genuine full Gibbs vector. -/
theorem tfimSiteParent_gibbsVector_zero (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    tfimSiteParent L b K g i (gaussianVectorizeEquiv _
      (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))) = 0 := by
  change -(gaussianVectorGenerator _ _ (gaussianVectorizeEquiv _ (gibbsSqrt _ _))) = 0
  rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _
    (fun a : Fin 3 => pauliProposals_isHermitian L (i,a)), map_zero, neg_zero]


end TFIMCKG
