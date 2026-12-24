module
public import TFIMCKG.EntropyFlowResidualPhysicalCut
public import TFIMCKG.RegionalPhysicalCut
import all TFIMCKG.RegionalDissipativeCut
import all TFIMCKG.RegionalPhysicalCut

/-! Actual physical regional cut on a box of coupling parameters. Choose
one LR velocity and one Fourier weight before K,g, rather than choosing
separate constants at every point on the interpolation path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder ComplexOrder CStarAlgebra

theorem entropyFlow_uniform_pauli_history (M : ℝ) {K g : ℝ} (hKg : max |K| |g|≤M)
    (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ) (hr : 0<r) (a : Fin 3) (t : ℝ) :
    let Q := hamiltonian L b K g
    let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    let p := pauliProposals L (x,a)
    ‖heisenbergTime Q p t-heisenbergTime R p t‖≤
      (2+10*M)*min 1 (Real.exp (-((r:ℝ)-1)+(1+20*M*Real.exp 1)*|t|)) := by
  intro Q R p
  apply (tfim_pauli_realTimeCut_ball L b K g x r hr a t).trans
  have h₀ : (0:ℝ)≤max |K| |g| := (abs_nonneg K).trans (le_max_left _ _)
  apply exterior_increase_history_bound (by positivity)
  · linarith only [hKg]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKg (by norm_num)) (Real.exp_pos 1).le)

theorem entropyFlow_tfimDissipativeTerm_uniform_cut (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ), 0 < r →
      ∀ (a : Fin 3) (X : SpinCutMatrix (Site L)),
      let Q := hamiltonian L b K g
      let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
      let S := pauliProposals L (x,a)
      ‖regionalDissipativeTerm Q S X - regionalDissipativeTerm R S X‖ ≤
        C * Real.exp (-((r : ℝ)-1)) * ‖X‖ := by
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D * ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let W := ∫ z : ℝ, gaussianWeight z
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hW : 0 ≤ W := integral_nonneg fun _ => (gaussianWeight_pos _).le
  refine ⟨W*(4*B*C₀),by positivity,?_⟩
  intro K g hKg L b x r hr a X
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let S := pauliProposals L (x,a)
  let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian _ _ _ _
  obtain ⟨_,_,hq,hrate,hδ⟩ := gaussianFiltered_cut_bounds hQ hR S hD hν
    (entropyFlow_uniform_pauli_history M hKg L b x r hr a)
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
theorem entropyFlow_tfimSite_generator_uniform_cut_modulo_coherent (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ), 0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖(gaussianHeisenbergLinearMap H p).toContinuousLinearMap -
      (gaussianHeisenbergLinearMap R p).toContinuousLinearMap‖ ≤
      2*‖gaussianCoherent H p - gaussianCoherent R p‖ + C*Real.exp (-((r:ℝ)-1)) := by
  obtain ⟨C, hC, hb⟩ := entropyFlow_tfimDissipativeTerm_uniform_cut M hM
  refine ⟨3*C,by positivity,?_⟩
  intro K g hKg L b x r hr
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
  have hf (a : Fin 3) := hb K g hKg L b x r hr a X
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

theorem entropyFlow_tfimCoherent_uniform_cut (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
    0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖gaussianCoherent H p - gaussianCoherent R p‖ ≤ C*Real.exp (-θ*((r:ℝ)-1)) := by
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+ν)
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D * ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let W := ∫ z : ℝ, gaussianWeight z
  let U := ∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hW : 0 ≤ W := integral_nonneg fun _ => (gaussianWeight_pos _).le
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0 < θ := div_pos Real.pi_pos hden
  have hle : θ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν < 2*Real.pi := by
    change Real.pi / (Real.pi+ν) * ν < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hν]
  refine ⟨θ,3*W*Real.exp (1/8)*(2*B*C₀)*U,hθ,hle,by positivity,?_⟩
  intro K g hKg L b x r hr
  let p := fun a : Fin 3 => pauliProposals L (x,a)
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian _ _ _ _
  have hF (a : Fin 3) := gaussianFiltered_cut_bounds hQ hR (p a) hD hν
    (entropyFlow_uniform_pauli_history M hKg L b x r hr a)
  have hs (a : Fin 3) : ‖(gaussianNormalization : ℂ)‖*‖p a‖*(∫ t : ℝ, Real.exp (-t^2)) ≤ B := by
    dsimp only [B]; grw [show ‖p a‖ ≤ 1 from norm_pauliProposals_spectral_le L x a, mul_one]
  have hh := pCoherentComparison hQ hR p (fun a => pauliProposals_isHermitian L _) hB hC hθ.le hle hv
    (fun a v z => ((hF a).2.2.1 v z).trans (hs a))
    (fun a v z => ((hF a).2.2.2.1 v z).trans (hs a))
    (fun a v z => (hF a).2.2.2.2 v z)
  change ‖pEmbed (gaussianCoherent hQ p - gaussianCoherent hR p)‖ ≤ _
  simpa only [Fintype.card_fin, Nat.cast_ofNat, W,U,p] using hh

/-- Complete physical site-generator cut: coherent and dissipative contributions
both decay, for open and periodic boxes, in the induced spectral operator norm. -/
theorem entropyFlow_tfimSite_generator_uniform_cut (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
    0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖(gaussianHeisenbergLinearMap H p).toContinuousLinearMap -
      (gaussianHeisenbergLinearMap R p).toContinuousLinearMap‖ ≤
      C*Real.exp (-θ*((r:ℝ)-1)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := entropyFlow_tfimSite_generator_uniform_cut_modulo_coherent M hM
  obtain ⟨θ,C₂,hθ,hle,hC₂,h₂⟩ := entropyFlow_tfimCoherent_uniform_cut M hM
  refine ⟨θ,2*C₂+C₁,hθ,hle,by positivity,?_⟩
  intro K g hKg L b x r hr
  have hh := h₁ K g hKg L b x r hr
  have hc := h₂ K g hKg L b x r hr
  have hx : 0 ≤ (r : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hr : (1:ℝ) ≤ (r:ℝ))
  have he : Real.exp (-((r:ℝ)-1)) ≤ Real.exp (-θ*((r:ℝ)-1)) := by
    apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg (sub_nonneg.mpr hle) hx]
  apply hh.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_le_mul_of_nonneg_left he hC₁)).trans_eq (by ring)


end TFIMCKG
