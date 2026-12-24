module
public import TFIMCKG.EntropyFlowResidualContinuity

/-! The all-input convergent physical operator series has the exact
centered derivative on the normalized Gibbs root. The rotation is the
literal entropy rotation, not the U generator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1200000 in
theorem entropyFlowTFIMResidualSeries_on_root
    (L : ℕ) (b : Boundary) (K g A c : ℝ) (hc : 0<c) (x : Site L)
    (r₀ : ℕ) (hr : 2≤r₀) (o : SpinCutMatrix (Site L)) (D E : ℝ) (hD : 0≤D) (hE : 0≤E) :
    let R := regionalExpansionScale r₀
    let Φ j := (regionalResidualChannel b K g A x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let S := gibbsFourthRoot Q hQ
    let Ω := gibbsSqrt Q hQ
    (∀ j,‖Φ j o‖≤D*Real.exp (-c*(R j:ℝ))) →
    (∀ j k,k<j → ∀ X, ‖Φ j (Φ k X)-Φ j X‖≤(E*Real.exp (-c*(R j:ℝ)))*‖X‖) →
    (∑' j,entropyFlowTFIMResidualOperator L b K g A x r₀ j o) (gaussianVectorizeEquiv _ Ω) =
      gaussianVectorizeEquiv _ ((-1/2:ℂ) • (S*o*S)) := by
  intro R Φ Q hQ S Ω hMix hAbs
  let T (j : ℕ) := entropyFlowTFIMResidualOperator L b K g A x r₀ j o
  let Φ' (j : ℕ) := (regionalResidualChannel b K g A x r₀ j).toContinuousLinearMap
  let v := (gaussianVectorizeEquiv (SpinConfig (Site L))).toContinuousLinearEquiv
  let ev := ContinuousLinearMap.apply ℂ (ExteriorSpinHilbert (Site L)) (v Ω)
  have hT : Summable T := (entropyFlowTFIMResidualOperator_summable L b K g A c hc
    x r₀ hr o D E hD hE hMix hAbs).of_norm
  have hΦ' (j : ℕ) : Φ' j 1=1 := by
    let B := spinLightConeBall b x (R j)
    let p := exteriorTFIMRegionalProposal L B
    let t := Real.exp (A*(1+(R j:ℝ))^4)
    have h := gaussianRegionalSemigroupCP_unital hQ p (fun _=>pauliProposals_isHermitian L _)
      t (Real.exp_pos _).le
    exact h
  have hDec := (tfimRegional_residual_decomposition L b K g A c hc x r₀ hr o D E hD hE hMix hAbs).2.2
  let a (j : ℕ) := entropyFlowRegionalStep hQ (Φ' j) (regionalResidualIterate Φ o j) Ω
  have hSum : HasSum a ((-1/2:ℂ) • (S*o*S)) :=
    entropyFlowRegion_residual_hasSum_on_root hQ Φ' hΦ' o hDec
  have hf (j : ℕ) : ev (T j) =
      v (entropyFlowRegionalStep hQ (Φ' j) (regionalResidualIterate Φ o j) Ω) := by
    let B := spinLightConeBall b x (R j)
    let p := exteriorTFIMRegionalProposal L B
    let t := Real.exp (A*(1+(R j:ℝ))^4)
    change entropyFlowEuclideanStep hQ p t (regionalResidualIterate Φ o j) (gaussianVectorizeEquiv _ Ω)=_
    exact entropyFlowEuclideanStep_apply hQ p (fun _=>pauliProposals_isHermitian L _) t
      (Real.exp_pos _).le (regionalResidualIterate Φ o j) Ω
  change ev (∑'j,T j)=v ((-1/2:ℂ) • (S*o*S))
  rw [ev.map_tsum hT]
  simp_rw [hf]
  change (∑'j,v.toContinuousLinearMap (a j))=v.toContinuousLinearMap ((-1/2:ℂ) • (S*o*S))
  rw [←v.toContinuousLinearMap.map_tsum hSum.summable,hSum.tsum_eq]

theorem entropyFlowTFIMResidualOperator_skew
    (L : ℕ) (b : Boundary) (K g A : ℝ) (x : Site L)
    (r₀ j : ℕ) (o : SpinCutMatrix (Site L)) (ho : o.IsHermitian) :
    star (entropyFlowTFIMResidualOperator L b K g A x r₀ j o) =
      -entropyFlowTFIMResidualOperator L b K g A x r₀ j o := by
  let hQ := hamiltonian_isHermitian L b K g
  let R := regionalExpansionScale r₀
  let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  have hO (j : ℕ) : (regionalResidualIterate Φ o j).IsHermitian := by
    induction j with
    | zero => exact ho
    | succ j ih =>
      let B := spinLightConeBall b x (R j)
      let t := Real.exp (A*(1+(R j:ℝ))^4)
      let p := exteriorTFIMRegionalProposal L B
      let X := regionalResidualIterate Φ o j
      let F := regionalResidualChannel b K g A x r₀ j
      have hu : F 1=1 := gaussianRegionalSemigroupCP_unital hQ p
        (fun _=>pauliProposals_isHermitian L _) t (Real.exp_pos _).le
      have ht := (entropyCanonicalKraus_of_unital_cp F hu).1 X
      change (F X)ᴴ=F X
      have hX : Xᴴ=X := ih.eq
      rw [ht]
      simp only [entropyKrausChannel,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,hX,mul_assoc]
  let B := spinLightConeBall b x (R j)
  let p := exteriorTFIMRegionalProposal L B
  let t := Real.exp (A*(1+(R j:ℝ))^4)
  change star (entropyFlowEuclideanStep hQ p t (regionalResidualIterate Φ o j))=_
  exact entropyFlowEuclideanStep_skew hQ p (fun _=>pauliProposals_isHermitian L _)
    (fun _=>norm_pauliProposals_spectral_le ..) t _ (hO j)

theorem entropyFlowTFIMResidualSeries_skew
    (L : ℕ) (b : Boundary) (K g A : ℝ) (x : Site L) (r₀ : ℕ)
    (o : SpinCutMatrix (Site L)) (ho : o.IsHermitian) :
    star (∑' j,entropyFlowTFIMResidualOperator L b K g A x r₀ j o) =
      -(∑' j,entropyFlowTFIMResidualOperator L b K g A x r₀ j o) := by
  let T (j : ℕ) := entropyFlowTFIMResidualOperator L b K g A x r₀ j o
  change star (∑'j,T j)=-(∑'j,T j)
  calc
    _ = ∑'j,star (T j) := tsum_star (f:=T)
    _ = ∑'j,-T j := congrArg tsum (funext fun j=>entropyFlowTFIMResidualOperator_skew L b K g A x r₀ j o ho)
    _ = _ := tsum_neg

end TFIMCKG
