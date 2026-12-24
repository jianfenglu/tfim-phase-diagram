module
public import TFIMCKG.PhysicalPairedMoment
public import TFIMCKG.ProductPhysicalCuts

/-! The physical number estimate used for the entropy derivative. The
doubled-space unitary needs only a scalar reverse-cut transport bound
on single paired qubits. There is no unverified Kraus-amplification,
independent source moment, or regional column locality premise here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
universe uCol

/-- Uniform transported number bound for all physical weighted modular
filter endpoints admitted by regionalEntropyHSBound, in particular both
H- and C-columns of TFIM regional Gaussian semigroups. Uniformity is
in side length, boundary, and the common Kraus rank. The only transport
premise is scalar, independent of the endpoint column, and follows from
the ordinary reverse locality assertion in Appendix A Proposition 5.5
(stretched-exponential errors suffice). Constructing such a transport is a separate step. -/
theorem tfim_weighted_number_of_scalar_transport :
    ∃ D : ℝ,0≤D ∧ ∀ (L : ℕ) (b : Boundary) (K g : ℝ) {κ : Type uCol} [Fintype κ]
      (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L))) (U : ℝ),0≤U →
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    W (WithLp.toLp 2 (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))) =
      gaussianVectorizeEquiv _ ((R : SpinCutMatrix (Site L))*(R : SpinCutMatrix (Site L))) →
    (∀ (y : Site L) (a k : Bool) (w : ℕ),∃ V : SpinCutMatrix (Site L×Bool),
      V∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b y w) : Set (Site L×Bool)) ∧
      ‖(excitationTransportOnPaired W).symm (regionalXZ (y,a) k)-V‖≤U/(1+(w:ℝ))^8) →
    ∀ (A : Site L→κ→SpinCutMatrix (Site L)) (skew : Bool) (Z t : ℝ), 0≤Z →
    (∀x,regionalEntropyHSBound b x K g 4 skew (A x) Z t) →
    ∀Y,∑x,∑j,entropyTransportHSquared (entropyWeightedComm R (entropyModularFilter H (A x j) t) Y)≤
      (D*(1+U)*Z)^2*(inner ℂ (gaussianVectorizeEquiv _ Y)
        (transportedNumberOperator W (gaussianVectorizeEquiv _ Y))).re := by
  classical
  obtain ⟨D,hD,hn⟩ := weightedComm_number_of_transport_cuts.{0,uCol}
  obtain ⟨G,hG,hT⟩ := paired_column_transport_fourth_moment.{uCol}
  refine ⟨4*D*(16+G),by positivity,?_⟩
  intro L b K g κ _ W U hU H R hW he A skew Z t hZ hA Y
  let F (x : Site L) (j : κ) := entropyModularFilter H (A x j) t
  let B x j := excitationPhysicalAction R (F x j)
  let N : ℝ := (16+G*U)*(4*Z)
  have hN : 0≤N := by dsimp [N];positivity
  have hcut (x : Site L) (r : ℕ) :
      let S := spinLightConeBall b x r
      let e := (excitationSplit S).symm
      ∃ T : κ→Matrix (ExcConfig S) (ExcConfig S) ℂ,∀z,
        excitationColumnMass (fun j=>(excitationPullback W (B x j)).submatrix e e -
          T j ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ)) z ≤
        (N/(1+(r:ℝ))^4)^2*excitationVectorMass z := by
    intro S e
    have hM := paired_moment_of_physical_endpoint b x K g skew (A x) hZ (hA x)
    obtain ⟨T,hcut⟩ := hT L b (excitationTransportOnPaired W) U hU he x
      (fun j=>pairedPhysicalMatrix (B x j)) (4*Z) (by positivity) (fun w=>by
        obtain ⟨P,hP,hP',hE⟩ := hM w
        refine ⟨P,hP,hP',hE.trans ?_⟩
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)) r
    simp only [excitationTransportOnPaired_apply] at hcut
    exact excitationCuts_from_paired S (fun j=>excitationPullback W (B x j)) T _ (by positivity) hcut
  have hh := hn L b W R F N hN hW hcut Y
  rw [←excitationTransportedNumber_eq_expectation]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>by positivity))
  apply pow_le_pow_left₀ (mul_nonneg hD hN)
  dsimp only [N]
  nlinarith only [mul_nonneg (mul_nonneg hD hG) hZ,mul_nonneg (mul_nonneg hD hU) hZ]

end TFIMCKG
