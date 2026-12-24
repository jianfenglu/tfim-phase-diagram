module
public import TFIMCKG.EntropyFlowResidualSechCut

/-! Each exact regional term of the V flow has a supported physical
TFIM collar. The bound below is before optimizing the fifth-power scales. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1400000 in
theorem entropyFlowTFIMResidualOperator_physical_cut (K g A : ℝ) :
    ∃ θ D C c : ℝ,0<θ ∧ 0≤D ∧ 0≤C ∧ 0<c ∧ ∀
      (L : ℕ) (b : Boundary) (x : Site L) (r₀ : ℕ), 2≤r₀ →
    ∀ (o : SpinCutMatrix (Site L)), o∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) →
    ∀ (j ℓ : ℕ), regionalResidualCore θ A r₀ j≤ℓ/2 →
      regionalExpansionScale r₀ j+1<ℓ →
      let M := max |K| |g|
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
  obtain ⟨θ,D,hθ,hD,hraw⟩ := tfimRegional_raw_residual_localization K g A
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  obtain ⟨C,c,hC,hc,hHeat⟩ := exterior_tfim_uniform_ball_heat_cut_error M hM
  refine ⟨θ,D,C,c,hθ,hD,hC,hc,?_⟩
  intro L b x r₀ hr₀ o ho j ℓ hr hR M' ν η r R W B S t
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let Qc := spinInteriorHamiltonian (bonds L b) S K g
  let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
  let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  let O := regionalResidualIterate Φ o j
  obtain ⟨P,hP⟩ := hraw L b x r₀ hr₀ o ho j
  obtain ⟨hPmem,hPnorm,hPerr⟩ := hP r hr
  let m := entropyFlowSourcePartner hQc (P r)
  have hm := entropyFlowSourcePartner_tfim_cut_of_local_approximant L b K g x r ℓ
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
  have hε := hHeat K g le_rfl L b x R ℓ hR t (Real.exp_pos _).le
  have hR' : R≤ℓ := by change R+1<ℓ at hR; omega
  have h := entropyFlowTFIMResidualOperator_common_collar L b K g A x r₀ j ℓ hR'
    o m hm.1 ε δ hε hδ
  refine ⟨_,h.1,h.2.trans ?_⟩
  have h_ε : 0≤ε := by unfold ε; positivity
  calc
    _ ≤ 2*δ+2*(‖o‖/2)*ε := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) h_ε)
    _ = _ := by dsimp only [δ,ε,M']; ring

end TFIMCKG
