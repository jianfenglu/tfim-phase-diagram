module

public import TFIMCKG.RegionalCutFixed
public import TFIMCKG.GaussianCutFilter
public import TFIMCKG.SpinCutPropagation

/-! Physical operator-norm locality of the dissipative Gaussian term.
The coherent modular correction is kept separately and not discarded. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

section Estimates
open scoped Matrix.Norms.L2Operator

private theorem gain_diff_norm (J K X : Matrix n n ℂ) (b d : ℝ)
    (hJ : ‖J‖ ≤ b) (hK : ‖K‖ ≤ b) (hd : ‖J-K‖ ≤ d) :
    ‖Jᴴ*X*J-Kᴴ*X*K‖ ≤ 2*b*d*‖X‖ := by
  have hbn := (norm_nonneg J).trans hJ
  have hdn := (norm_nonneg (J-K)).trans hd
  have e : Jᴴ*X*J-Kᴴ*X*K = (J-K)ᴴ*X*J + Kᴴ*X*(J-K) := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  rw [e]
  calc
    _ ≤ ‖(J-K)ᴴ*X*J‖ + ‖Kᴴ*X*(J-K)‖ := norm_add_le _ _
    _ ≤ (‖(J-K)ᴴ‖*‖X‖)*‖J‖ + (‖Kᴴ‖*‖X‖)*‖J-K‖ := by
      gcongr <;> apply (norm_mul_le _ _).trans <;> gcongr <;> apply norm_mul_le
    _ ≤ (d*‖X‖)*b+(b*‖X‖)*d := by simp only [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = _ := by ring

private theorem loss_diff_norm (J K X : Matrix n n ℂ) (b d : ℝ)
    (hJ : ‖J‖ ≤ b) (hK : ‖K‖ ≤ b) (hd : ‖J-K‖ ≤ d) :
    ‖((Jᴴ*J)*X + X*(Jᴴ*J)) - ((Kᴴ*K)*X + X*(Kᴴ*K))‖ ≤ 4*b*d*‖X‖ := by
  have hbn := (norm_nonneg J).trans hJ
  have hdn := (norm_nonneg (J-K)).trans hd
  let T := Jᴴ*J-Kᴴ*K
  have he : Jᴴ*J-Kᴴ*K = (J-K)ᴴ*J + Kᴴ*(J-K) := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  have ht : ‖T‖ ≤ 2*b*d := by
    change ‖Jᴴ*J-Kᴴ*K‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖(J-K)ᴴ*J‖ + ‖Kᴴ*(J-K)‖ := norm_add_le _ _
      _ ≤ ‖(J-K)ᴴ‖*‖J‖+‖Kᴴ‖*‖J-K‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ d*b+b*d := by simp only [Matrix.l2_opNorm_conjTranspose]; gcongr
      _ = _ := by ring
  have e : ((Jᴴ*J)*X + X*(Jᴴ*J)) - ((Kᴴ*K)*X + X*(Kᴴ*K)) = T*X + X*T := by
    unfold T; noncomm_ring
  rw [e]
  calc
    _ ≤ ‖T*X‖ + ‖X*T‖ := norm_add_le _ _
    _ ≤ ‖T‖*‖X‖+‖X‖*‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (2*b*d)*‖X‖+‖X‖*(2*b*d) := by gcongr
    _ = _ := by ring

/-- One physical dissipator is Lipschitz in its jump, quadratically in the
jump scale but linearly in the jump *difference*. -/
theorem regionalDissipator_diff_norm (J K X : Matrix n n ℂ) (b d : ℝ)
    (hJ : ‖J‖ ≤ b) (hK : ‖K‖ ≤ b) (hd : ‖J-K‖ ≤ d) :
    ‖heisenbergJumpDissipator J X-heisenbergJumpDissipator K X‖ ≤ 4*b*d*‖X‖ := by
  let A := (Jᴴ*J)*X+X*(Jᴴ*J)
  let B := (Kᴴ*K)*X+X*(Kᴴ*K)
  have e : heisenbergJumpDissipator J X - heisenbergJumpDissipator K X =
      (Jᴴ*X*J-Kᴴ*X*K) - (1/2 : ℂ) • (A-B) := by
    unfold heisenbergJumpDissipator; rw [smul_sub]; dsimp only [A,B]; abel
  rw [e]
  calc
    _ ≤ ‖Jᴴ*X*J-Kᴴ*X*K‖ + ‖(1/2 : ℂ) • (A-B)‖ := norm_sub_le _ _
    _ ≤ 2*b*d*‖X‖ + (1/2 : ℝ)*(4*b*d*‖X‖) := by
      rw [norm_smul, norm_div]; norm_num only [norm_one, Complex.norm_ofNat]
      exact add_le_add (gain_diff_norm J K X b d hJ hK hd) (by gcongr; exact loss_diff_norm J K X b d hJ hK hd)
    _ = _ := by ring
end Estimates

section Integrals
open scoped Matrix.Norms.Operator

/-- The original physical dissipative term in the project’s Bochner integral
model, before the separate modular-coherent correction is added. -/
def regionalDissipativeTerm (Q S X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ z : ℝ, gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q S z) X

private def dEmbed :
    Matrix n n ℂ →L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  Matrix.toEuclideanCLM.toAlgEquiv.toLinearMap.toContinuousLinearMap

private theorem dFrequencyComparison {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (S X : Matrix n n ℂ) (b d : ℝ)
    (hbQ : ∀ z, ‖dEmbed (gaussianJump Q S z)‖ ≤ b)
    (hbR : ∀ z, ‖dEmbed (gaussianJump R S z)‖ ≤ b)
    (hd : ∀ z, ‖dEmbed (gaussianJump Q S z - gaussianJump R S z)‖ ≤ d) :
    ‖dEmbed (regionalDissipativeTerm Q S X-regionalDissipativeTerm R S X)‖ ≤
      (∫ z : ℝ, gaussianWeight z) * (4*b*d*‖dEmbed X‖) := by
  let F (H : Matrix n n ℂ) (z : ℝ) := gaussianWeight z • heisenbergJumpDissipator (gaussianJump H S z) X
  have hi (H : Matrix n n ℂ) (hh : H.IsHermitian) : gaussianBochnerIntegrable (F H) :=
    integrable_weighted_gaussianJump hh S (fun J => heisenbergJumpDissipator J X)
      (by unfold heisenbergJumpDissipator; fun_prop)
  let f (z : ℝ) := F Q z - F R z
  have hfi : gaussianBochnerIntegrable f := (hi Q hQ).sub (hi R hR)
  have eq : regionalDissipativeTerm Q S X-regionalDissipativeTerm R S X = ∫ z : ℝ, f z :=
    (integral_sub (hi Q hQ) (hi R hR)).symm
  let E := (dEmbed (n := n)).restrictScalars ℝ
  have hcomm : (∫ z : ℝ, E (f z)) = E (∫ z : ℝ, f z) := E.integral_comp_comm hfi
  rw [eq]
  change ‖E (∫ z : ℝ, f z)‖ ≤ _
  rw [← hcomm]
  calc
    _ ≤ ∫ z : ℝ, ‖E (f z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, gaussianWeight z * (4*b*d*‖dEmbed X‖) := by
      apply integral_mono (E.integrable_comp hfi).norm (integrable_gaussianWeight.mul_const _)
      intro z
      dsimp only [f,F]
      rw [← smul_sub]
      let Y := heisenbergJumpDissipator (gaussianJump Q S z) X - heisenbergJumpDissipator (gaussianJump R S z) X
      have hnorm : ‖E (gaussianWeight z • Y)‖ = gaussianWeight z * ‖E Y‖ := by
        calc
          _ = ‖gaussianWeight z • E Y‖ := congrArg norm (E.map_smul (gaussianWeight z) Y)
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos z)]
      change ‖E (gaussianWeight z • Y)‖ ≤ _
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left
        (regionalDissipator_diff_norm _ _ X b d (hbQ z) (hbR z) (hd z)) (gaussianWeight_pos z).le
    _ = _ := integral_mul_const _ _
end Integrals


open scoped Matrix.Norms.L2Operator

/-- Uniform, physical operator-norm exponential cut estimate for one literal
site/proposal dissipator. No mixing or entropy inequality is used. -/
theorem tfimDissipativeTerm_cut_exp (K g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ), 0 < r →
      ∀ (a : Fin 3) (X : SpinCutMatrix (Site L)),
      let Q := hamiltonian L b K g
      let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
      let S := pauliProposals L (x,a)
      ‖regionalDissipativeTerm Q S X - regionalDissipativeTerm R S X‖ ≤
        C * Real.exp (-((r : ℝ)-1)) * ‖X‖ := by
  let M := max |K| |g|
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D * ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let W := ∫ z : ℝ, gaussianWeight z
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hW : 0 ≤ W := integral_nonneg fun _ => (gaussianWeight_pos _).le
  refine ⟨W*(4*B*C₀),by positivity,?_⟩
  intro L b x r hr a X
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let S := pauliProposals L (x,a)
  let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian _ _ _ _
  obtain ⟨_,_,hq,hrate,hδ⟩ := gaussianFiltered_cut_bounds hQ hR S hD hν
    (tfim_pauli_realTimeCut_ball L b K g x r hr a)
  have hs' : ‖(gaussianNormalization : ℂ)‖ * ‖S‖ * (∫ t : ℝ, Real.exp (-t^2)) ≤ B := by
    dsimp [B]; grw [show ‖S‖ ≤ 1 from norm_pauliProposals_spectral_le L x a, mul_one]
  have h1 (z : ℝ) : ‖gaussianJump Q S z‖ ≤ B := by simpa using (hq 0 z).trans hs'
  have h2 (z : ℝ) : ‖gaussianJump R S z‖ ≤ B := by simpa using (hrate 0 z).trans hs'
  have hh (z : ℝ) : ‖gaussianJump Q S z - gaussianJump R S z‖ ≤ C₀ * Real.exp (-((r : ℝ)-1)) := by
    simpa [C₀] using (hδ 0 z).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  calc
    _ ≤ W * (4*B*(C₀ * Real.exp (-((r : ℝ)-1)))*‖X‖) := dFrequencyComparison hQ hR S X _ _ h1 h2 hh
    _ = _ := by ring

/-- Precise physical reduction, uniform in L, both boundary conditions,
the site and cut radius: all of the unaccounted generator error is confined
to the *actual coherent* correction. This is not the full physical LR bound. -/
theorem tfimSitePhysical_generator_cut_modulo_coherent (K g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ), 0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖(gaussianHeisenbergLinearMap H p).toContinuousLinearMap -
      (gaussianHeisenbergLinearMap R p).toContinuousLinearMap‖ ≤
      2*‖gaussianCoherent H p - gaussianCoherent R p‖ + C*Real.exp (-((r:ℝ)-1)) := by
  obtain ⟨C, hC, hb⟩ := tfimDissipativeTerm_cut_exp K g
  refine ⟨3*C,by positivity,?_⟩
  intro L b x r hr
  let p := fun a : Fin 3 => pauliProposals L (x,a)
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian _ _ _ _
  let H := gaussianCoherent hQ p - gaussianCoherent hR p
  let δ := C * Real.exp (-((r:ℝ)-1))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  change ‖gaussianHeisenbergLinearMap hQ p X - gaussianHeisenbergLinearMap hR p X‖ ≤ _
  rw [gaussianHeisenbergLinearMap_apply hQ p (fun _ => pauliProposals_isHermitian L _) X,
    gaussianHeisenbergLinearMap_apply hR p (fun _ => pauliProposals_isHermitian L _) X]
  have e : gaussianHeisenberg hQ p X - gaussianHeisenberg hR p X =
      Complex.I • (H*X-X*H) + ∑ a, (regionalDissipativeTerm Q (p a) X-regionalDissipativeTerm R (p a) X) := by
    unfold gaussianHeisenberg H regionalDissipativeTerm
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  have hf (a : Fin 3) := hb L b x r hr a X
  have hsum : ‖∑ a, (regionalDissipativeTerm Q (p a) X-regionalDissipativeTerm R (p a) X)‖ ≤
      3 * (δ * ‖X‖) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, (δ*‖X‖) := Finset.sum_le_sum fun a _ => hf a
      _ = _ := by simp
  have hco : ‖Complex.I • (H*X-X*H)‖ ≤ 2*‖H‖*‖X‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    ring
  apply (norm_add_le _ _).trans
  exact (add_le_add hco hsum).trans_eq (by dsimp only [δ,H]; ring)

end TFIMCKG
