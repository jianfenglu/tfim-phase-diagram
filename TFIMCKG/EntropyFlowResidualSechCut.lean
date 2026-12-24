module
public import TFIMCKG.EntropyFlowResidualLocalCommutator

/-! The exact half-mass sech filter of the centered residual, not the
different tanh dressing used by the weighted Kraus-column estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

theorem entropyFlowSechExpMoment_integrable {κ : ℝ} (hκ : κ<2*Real.pi) :
    Integrable (fun t : ℝ => gaussianParentTimeWeight t * Real.exp (κ*|t|)) := by
  have hw : Continuous gaussianParentTimeWeight := by
    unfold gaussianParentTimeWeight
    exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')
  refine ((exterior_integrable_exp_abs (sub_pos.mpr hκ)).const_mul 2).mono'
    ((hw.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun t=>?_)
  change ‖gaussianParentTimeWeight t*Real.exp (κ*|t|)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (gaussianParentTimeWeight_le_abs _) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring

section Generic
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entropyFlowSourcePartner_eq_average {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (o : Matrix n n ℂ) :
    entropyFlowSourcePartner hQ o=∫ t : ℝ, gaussianParentTimeWeight t • heisenbergTime Q o t := by
  rw [entropyFlowSourcePartner_eq_halfSech hQ]
  unfold modularSechScreen
  simp only [one_mul]
  rw [two_smul,smul_add,←add_smul]
  norm_num

private theorem entropyFlowSourcePartner_integrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (o : Matrix n n ℂ) :
    Integrable (fun t => gaussianParentTimeWeight t • heisenbergTime Q o t) := by
  have hc : Continuous (heisenbergTime Q o) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_heisenbergTime_cut Q o t).continuousAt
  apply integrable_gaussianParentTimeWeight.smul_bdd ‖o‖ hc.aestronglyMeasurable
  exact ae_of_all _ fun t => (norm_heisenbergTime_spectral Q o hQ t).le

theorem entropyFlowSourcePartner_sub {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A B : Matrix n n ℂ) :
    entropyFlowSourcePartner hQ (A-B)=entropyFlowSourcePartner hQ A-entropyFlowSourcePartner hQ B := by
  rw [entropyFlowSourcePartner_eq_average hQ, entropyFlowSourcePartner_eq_average hQ,
    entropyFlowSourcePartner_eq_average hQ,← integral_sub
      (entropyFlowSourcePartner_integrable hQ A) (entropyFlowSourcePartner_integrable hQ B)]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by simp [heisenbergTime,Matrix.mul_sub,Matrix.sub_mul,smul_sub]

theorem entropyFlowSourcePartner_lipschitz {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A B : Matrix n n ℂ) :
    ‖entropyFlowSourcePartner hQ A-entropyFlowSourcePartner hQ B‖≤‖A-B‖/2 := by
  rw [← entropyFlowSourcePartner_sub hQ]
  exact entropyFlowSourcePartner_norm hQ (A-B)

theorem entropyFlowSourcePartner_cut_of_history {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A B : Matrix n n ℂ) {b κ : ℝ} (hκ : κ<2*Real.pi)
    (ht : ∀u,‖heisenbergTime Q A u-heisenbergTime R B u‖≤b*Real.exp (κ*|u|)) :
    ‖entropyFlowSourcePartner hQ A-entropyFlowSourcePartner hR B‖≤b*sechExpMoment κ := by
  rw [entropyFlowSourcePartner_eq_average hQ,entropyFlowSourcePartner_eq_average hR,
    ← integral_sub (entropyFlowSourcePartner_integrable hQ A) (entropyFlowSourcePartner_integrable hR B)]
  apply (norm_integral_le_integral_norm _).trans
  rw [sechExpMoment,←integral_const_mul]
  apply integral_mono ((entropyFlowSourcePartner_integrable hQ A).sub
    (entropyFlowSourcePartner_integrable hR B)).norm ((entropyFlowSechExpMoment_integrable hκ).const_mul b)
  intro t
  change ‖gaussianParentTimeWeight t • heisenbergTime Q A t -
      gaussianParentTimeWeight t • heisenbergTime R B t‖≤_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianParentTimeWeight_pos _)]
  exact (mul_le_mul_of_nonneg_left (ht t) (gaussianParentTimeWeight_pos _).le).trans_eq (by ring)

theorem entropyFlowSourcePartner_cut_of_capped_history {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A B : Matrix n n ℂ) {b x ν θ : ℝ}
    (hb : 0≤b) (hθ : 0≤θ) (hθ' : θ≤1) (hκ : θ*ν<2*Real.pi)
    (ht : ∀u,‖heisenbergTime Q A u-heisenbergTime R B u‖≤b*min 1 (Real.exp (-x+ν*|u|))) :
    ‖entropyFlowSourcePartner hQ A-entropyFlowSourcePartner hR B‖≤
      b*Real.exp (-θ*x)*sechExpMoment (θ*ν) := by
  apply entropyFlowSourcePartner_cut_of_history hQ hR A B hκ
  intro u
  let w := -x+ν*|u|
  have hm : min 1 (Real.exp w) ≤ Real.exp (θ*w) := by
    by_cases h : 0 ≤ w
    · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hθ h))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (neg_nonneg.mpr (le_of_not_ge h))]))
  exact (ht u).trans ((mul_le_mul_of_nonneg_left hm hb).trans_eq (by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    unfold w
    ring))

end Generic

theorem entropyFlowSourcePartner_mem_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ι} {Q A : SpinCutMatrix ι} (hQ : Q.IsHermitian)
    (hQS : Q∈spinCutAlgebra S) (hA : A∈spinCutAlgebra S) :
    entropyFlowSourcePartner hQ A∈spinCutAlgebra S := by
  rw [entropyFlowSourcePartner_eq_halfSech hQ]
  exact (spinCutAlgebra S).smul_mem (modularSechScreen_mem_spinAlg S Q A hQS hA 1) _

/-- Cut the source through the *actual* unperturbed finite-volume TFIM orbit.
The first error is the local residual approximant; the second cuts its orbit.
Choosing the already checked centered residual approximation at ℓ/2 gives
both errors with an exponential collar. -/
theorem entropyFlowSourcePartner_tfim_cut_of_local_approximant (L : ℕ) (b : Boundary)
    (K g : ℝ) (x : Site L) (r ℓ : ℕ) (hr : r≤ℓ)
    (A B : SpinCutMatrix (Site L)) (hB : B∈spinCutAlgebra (spinLightConeBall b x r:Set _)) :
    let M := max |K| |g|
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let _Q := hamiltonian L b K g
    let _R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x ℓ) K g
    let hQ := hamiltonian_isHermitian L b K g
    let hR := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x ℓ) K g
    let m := entropyFlowSourcePartner hR B
    m∈spinCutAlgebra (spinLightConeBall b x ℓ:Set _) ∧
    ‖entropyFlowSourcePartner hQ A-m‖≤‖A-B‖/2+
      ((2+10*((spinLightConeBall b x r).card:ℝ)*M)*‖B‖)*
        Real.exp (-θ*((ℓ:ℝ)-1-(r:ℝ)))*sechExpMoment (θ*ν) := by
  intro M ν θ Q R hQ hR m
  let W := spinLightConeBall b x r
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  have hBS : B∈spinCutAlgebra (spinLightConeBall b x ℓ:Set _) :=
    exterior_spinCut_mono (fun y hy=>(mem_spinLightConeBall_iff_dist b x y ℓ).mpr
      (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le hr)) hB
  refine ⟨entropyFlowSourcePartner_mem_spinAlg hR (spinInterior_mem _ _ _ _) hBS,?_⟩
  have hCut := entropyFlowSourcePartner_cut_of_capped_history hQ hR B B
    (b:=(2+10*(W.card:ℝ)*M)*‖B‖) (x:=(ℓ:ℝ)-1-(r:ℝ))
    (by positivity) hθ hle hv (tfim_region_realTimeCut_ball L b K g x r ℓ hr W (by rfl) B hB)
  exact (norm_sub_le_norm_sub_add_norm_sub (entropyFlowSourcePartner hQ A)
    (entropyFlowSourcePartner hQ B) m).trans
    (add_le_add (entropyFlowSourcePartner_lipschitz hQ A B) hCut)

end TFIMCKG
