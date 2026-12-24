module
public import TFIMCKG.EntropyFlowUniformRawResidual
public import TFIMCKG.EntropyFlowResidualQuarticAdmissible

/-! Common coupling-box uniform per-summand cutoff of the actual V
regional heat and centered residual source. No relaxation assumption
enters this spatial estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1000000 in
theorem entropyFlow_uniform_source_partner_cut (M : ℝ) (hM : 0≤M) (L : ℕ) (b : Boundary)
    (K g : ℝ) (hKg : max |K| |g|≤M) (x : Site L) (r ℓ : ℕ) (hr : r≤ℓ)
    (A B : SpinCutMatrix (Site L)) (hB : B∈spinCutAlgebra (spinLightConeBall b x r:Set _)) :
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
  intro ν θ Q R hQ hR m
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
  have hhist (u : ℝ) :
      ‖heisenbergTime Q B u-heisenbergTime R B u‖≤
        ((2+10*(W.card:ℝ)*M)*‖B‖)*min 1 (Real.exp (-((ℓ:ℝ)-1-(r:ℝ))+ν*|u|)) := by
    apply (tfim_region_realTimeCut_ball L b K g x r ℓ hr W (by rfl) B hB u).trans
    have h0 : (0:ℝ)≤max |K| |g| := (abs_nonneg K).trans (le_max_left _ _)
    apply exterior_increase_history_bound (by positivity)
    · gcongr
    · unfold ν
      gcongr
  have hCut := entropyFlowSourcePartner_cut_of_capped_history hQ hR B B
    (b:=(2+10*(W.card:ℝ)*M)*‖B‖) (x:=(ℓ:ℝ)-1-(r:ℝ))
    (by positivity) hθ hle hv hhist
  exact (norm_sub_le_norm_sub_add_norm_sub (entropyFlowSourcePartner hQ A)
    (entropyFlowSourcePartner hQ B) m).trans
    (add_le_add (entropyFlowSourcePartner_lipschitz hQ A B) hCut)


set_option maxHeartbeats 1400000 in
theorem entropyFlow_uniform_residual_physical_cut (M A : ℝ) (hM : 0≤M) :
    ∃ θ D C c : ℝ,0<θ ∧ 0≤D ∧ 0≤C ∧ 0<c ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀
      (L : ℕ) (b : Boundary) (x : Site L) (r₀ : ℕ), 2≤r₀ →
    ∀ (o : SpinCutMatrix (Site L)), o∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) →
    ∀ (j ℓ : ℕ), regionalResidualCore θ A r₀ j≤ℓ/2 →
      regionalExpansionScale r₀ j+1<ℓ →
      let ν := 1+20*M*Real.exp 1
      let η := Real.pi/(Real.pi+ν)
      let r := ℓ/2
      let R := regionalExpansionScale r₀ j
      let W := spinLightConeBall b x r
      let B := spinLightConeBall b x R
      let S := spinLightConeBall b x ℓ
      let t := Real.exp (A*(1+(R:ℝ))^4)
      ∃ T : EntropyFlowSpinOp L, exteriorDoubledLocalCLM (S:Set _) T ∧
        ‖entropyFlowTFIMResidualOperator L b K g A x r₀ j o - T‖ ≤
          D*‖o‖*Real.exp (-(θ/8)*(r:ℝ))+
          2*((2+10*(W.card:ℝ)*M)*‖o‖)*
            Real.exp (-η*((ℓ:ℝ)-1-(r:ℝ)))*sechExpMoment (η*ν)+
          ‖o‖*(t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1))) := by
  obtain ⟨θ,D,hθ,hD,hraw⟩ := entropyFlow_uniform_raw_residual_localization M A hM
  obtain ⟨C,c,hC,hc,hHeat⟩ := exterior_tfim_uniform_ball_heat_cut_error M hM
  refine ⟨θ,D,C,c,hθ,hD,hC,hc,?_⟩
  intro K g hKg L b x r₀ hr₀ o ho j ℓ hr hR ν η r R W B S t
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let Qc := spinInteriorHamiltonian (bonds L b) S K g
  let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
  let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  let O := regionalResidualIterate Φ o j
  obtain ⟨P,hP⟩ := hraw K g hKg L b x r₀ hr₀ o ho j
  obtain ⟨hPmem,hPnorm,hPerr⟩ := hP r hr
  let m := entropyFlowSourcePartner hQc (P r)
  have hm := entropyFlow_uniform_source_partner_cut M hM L b K g hKg x r ℓ
    (Nat.div_le_self ..) O (P r) hPmem
  have hn : ‖m‖≤‖o‖/2 := (entropyFlowSourcePartner_norm hQc (P r)).trans
    (div_le_div_of_nonneg_right hPnorm (by norm_num))
  let δ := D*‖o‖*Real.exp (-(θ/8)*(r:ℝ))/2+
    ((2+10*(W.card:ℝ)*M)*‖o‖)*Real.exp (-η*((ℓ:ℝ)-1-(r:ℝ)))*sechExpMoment (η*ν)
  let ε := t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1))
  have hMoment : 0≤sechExpMoment (η*ν) := by
    apply MeasureTheory.integral_nonneg
    intro u
    exact mul_nonneg (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le
  have hδ : ‖entropyFlowSourcePartner hQ O-m‖≤δ := by
    apply hm.2.trans
    unfold δ
    refine add_le_add (div_le_div_of_nonneg_right hPerr (by norm_num)) ?_
    have hB : 0≤2+10*(W.card:ℝ)*M := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPnorm hB) (Real.exp_pos _).le)
      hMoment
  have hε := hHeat K g hKg L b x R ℓ hR t (Real.exp_pos _).le
  have hR' : R≤ℓ := by change R+1<ℓ at hR; omega
  have h := entropyFlowTFIMResidualOperator_common_collar L b K g A x r₀ j ℓ hR'
    o m hm.1 ε δ hε hδ
  refine ⟨_,h.1,h.2.trans ?_⟩
  have h_ε : 0≤ε := by unfold ε; positivity
  calc
    _ ≤ 2*δ+2*(‖o‖/2)*ε := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) h_ε)
    _ = _ := by dsimp only [δ,ε]; ring


end TFIMCKG
