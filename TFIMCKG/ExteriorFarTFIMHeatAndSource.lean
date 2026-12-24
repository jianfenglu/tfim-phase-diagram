module
public import TFIMCKG.ExteriorFarScreenedSource
public import TFIMCKG.ExteriorPhysicalWordClock

/-! Physical instance of the far heat and screened-source estimates. The
regional sampler is the canonical collection of three Pauli proposals;
the exterior term is arbitrary Hermitian, not a perturbatively small field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

def exteriorFarVelocity (K g : ℝ) : ℝ := 1+10*(2*max |K| |g|)*Real.exp 1

def exteriorFarVelocityFraction (K g : ℝ) : ℝ :=
  Real.pi/(Real.pi+exteriorFarVelocity K g)

private theorem exterior_far_velocity_budget (K g : ℝ) :
    let ν := exteriorFarVelocity K g
    let θ := exteriorFarVelocityFraction K g
    0≤θ ∧ θ≤1 ∧ 0≤θ*ν ∧ θ*ν<2*Real.pi := by
  intro ν θ
  have hν : 0≤ν := by unfold ν exteriorFarVelocity; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  refine ⟨hθ,(div_le_iff₀ hden).mpr (by linarith),mul_nonneg hθ hν,?_⟩
  change Real.pi/(Real.pi+ν)*ν<_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
  nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]

set_option maxHeartbeats 900000 in
theorem exterior_far_tfim_heat_and_source (b : Boundary) (K g : ℝ)
    (i : Site L) (r R : ℕ) (hr : r≤R)
    (O O₀ : SpinCutMatrix (Site L×Bool)) (hO : O.IsHermitian)
    (F X : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (B Y : Finset (Site L)) (d t : ℝ) (hd : ‖O-O₀‖≤d) (ht : 0≤t) :
    let C := spinLightConeBall b i r
    let S := spinLightConeBall b i R
    O₀∈spinCutAlgebra (excitationPairedSet C:Set (Site L×Bool)) →
    F∈spinCutAlgebra ((S:Set (Site L))ᶜ) →
    Disjoint S B →
    X∈spinCutAlgebra (Y:Set (Site L)) → Disjoint S Y →
    let Q := hamiltonian L b K g+F
    let hQ := (hamiltonian_isHermitian L b K g).add hF
    let p := exteriorTFIMRegionalProposal L B
    let A := exteriorLRPairedMap (Site L) O
    let P := exteriorDoubledHeatEuclidean hQ p t
    let θ := exteriorFarVelocityFraction K g
    let κ := θ*exteriorFarVelocity K g
    let e := (2+10*(C.card:ℝ)*max |K| |g|)*‖O₀‖*Real.exp (-θ*((R-1-r:ℕ):ℝ))
    (‖A*P-P*A‖≤t*(3*(B.card:ℝ))*(2*exteriorFarGaussianZeroth*exteriorFarFrequencyMoment)*
        exteriorFarGaussianClock κ (2*d) (2*e)) ∧
    (∀ left, ‖A*exteriorMultiplier left (gibbsSourceScreen Q X)-
        exteriorMultiplier left (gibbsSourceScreen Q X)*A‖ ≤
      2*‖X‖*(d+(2*sechExpMoment κ)^2*e)) := by
  intro C S hOC hFS hSB hXY hSY Q hQ p A P θ κ e
  obtain ⟨hθ,hθ₁,hκ,hk⟩ := exterior_far_velocity_budget K g
  have hd₀ : 0≤d := (norm_nonneg _).trans hd
  have he : 0≤e := by unfold e; positivity
  have hHist (W : Finset (Site L)) (X₁ : SpinCutMatrix (Site L))
      (hX₁ : X₁∈spinCutAlgebra (W:Set (Site L))) (hW : Disjoint S W)
      (left : Bool) (v : ℝ) :
      ‖A*exteriorMultiplier left (heisenbergTime Q X₁ v)-
        exteriorMultiplier left (heisenbergTime Q X₁ v)*A‖≤
        2*‖X₁‖*(d+e*Real.exp (κ*|v|)) :=
    exterior_far_tfim_history_commutator b K g left i r R hr O O₀ F X₁ W hF d θ hd hθ hθ₁
      v hOC hFS hX₁ hW
  constructor
  · let J := regionalMatrixReindex (physicalDoubledRegister (Site L)) O
    have hJ : J.IsHermitian := by
      change star (regionalMatrixReindex (physicalDoubledRegister (Site L)) O) = _
      rw [← map_star]
      exact congrArg _ hO.eq
    have hp (a : B×Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L _
    have hn (a : B×Fin 3) : ‖p a‖≤1 := norm_pauliProposals_spectral_le ..
    have hPauli (a : B×Fin 3) (left : Bool) (v : ℝ) :
        ‖exteriorFarCLMComm (Matrix.toEuclideanCLM (𝕜:=ℂ) J) left (heisenbergTime Q (p a) v)‖≤
          2*d+(2*e)*Real.exp (κ*|v|) := by
      let W : Finset (Site L) := {a.1.1}
      have hh : Disjoint S W := Finset.disjoint_of_subset_right
        (Finset.singleton_subset_iff.mpr a.1.property) hSB
      have hpa : p a∈spinCutAlgebra (W:Set (Site L)) := by
        simpa [W,p] using exterior_regionalProposal_mem L B a
      have hx := hHist W (p a) hpa hh left v
      rw [exterior_far_clm_comm_apply]

      exact hx.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hn a) (by norm_num)) (by positivity)).trans_eq (by ring))
    have hh := exterior_far_actual_regional_heat_of_history hQ p hp hn J hJ
      (fun _=>2*d) (fun _=>2*e) κ t (fun _=>by positivity) (fun _=>by positivity) hκ hk ht hPauli
    change ‖A*P-P*A‖≤_ at hh
    apply hh.trans
    have hS : 0≤exteriorFarFrequencyMoment := by
      unfold exteriorFarFrequencyMoment
      exact integral_nonneg fun z=>mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _)
    have hC : 0≤exteriorFarGaussianClock κ (2*d) (2*e) := by
      unfold exteriorFarGaussianClock sechExpMoment
      have h₀ := exterior_far_gaussian_zeroth_nonneg
      have h₁ := exterior_far_gaussian_growth_nonneg κ
      have hw : 0≤∫ v : ℝ,gaussianParentTimeWeight v := integral_nonneg
        (fun v=>(gaussianParentTimeWeight_pos v).le)
      have hm : 0≤∫ v : ℝ,gaussianParentTimeWeight v*Real.exp (κ*|v|) :=
        integral_nonneg (fun v=>mul_nonneg (gaussianParentTimeWeight_pos v).le (Real.exp_pos _).le)
      positivity
    let F₀ := exteriorFarFrequencyMoment
    let G₀ := exteriorFarGaussianZeroth
    let C₀ := exteriorFarGaussianClock κ (2*d) (2*e)
    have hpoint (a : B×Fin 3) :
        (2*(G₀*‖p a‖)*F₀)*C₀ ≤ (2*G₀*F₀)*C₀ := by
      have h := hn a
      have hG : 0≤G₀ := exterior_far_gaussian_zeroth_nonneg
      have hF : 0≤F₀ := hS
      have hC' : 0≤C₀ := hC
      calc
        _ ≤ (2*(G₀*1)*F₀)*C₀ := by gcongr
        _ = _ := by rw [mul_one]
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hpoint a)
    apply (mul_le_mul_of_nonneg_left hsum ht).trans_eq
    have hcard : (Fintype.card (B×Fin 3):ℝ)=3*(B.card:ℝ) := by
      simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    unfold G₀ F₀ C₀
    ring
  · intro left
    have hx (v : ℝ) :
        ‖A*exteriorMultiplier left (heisenbergTime Q X v)-
          exteriorMultiplier left (heisenbergTime Q X v)*A‖ ≤
          2*‖X‖*d+(2*‖X‖*e)*Real.exp (κ*|v|) :=
      (hHist Y X hXY hSY left v).trans_eq (by ring)
    have hb := exterior_far_screened_multiplier_of_history hQ X A left κ
      (2*‖X‖*d) (2*‖X‖*e) hκ hk (by positivity) hx
    exact hb.trans_eq (by ring)

end TFIMCKG
