module
public import TFIMCKG.EntropyFlowDerivativeSeries
public import TFIMCKG.RegionalEntropyDerivativeBound

/-! The exact derivative in §7.5 expands into the canonical physical
H/C lists already used in the rank-free endpoint estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def entropyFlowActualPairAction {L : ℕ} (b : Boundary) (K g A : ℝ)
    (x : Site L) (r₀ j : ℕ) (o Y : SpinCutMatrix (Site L)) (a : regionalPairIndex L) :
    ExteriorSpinHilbert (Site L) :=
  let H := regionalEntropyScaleH b K g A r₀ j x a
  let C := regionalEntropyScaleC b K g A r₀ j (fun _=>o) x a
  gaussianVectorizeEquiv _ (H*Y*C-C*Y*H)

theorem entropyFlow_actualResidual_apply_eq_sum_pairs
    (L : ℕ) (b : Boundary) (K g A : ℝ) (x : Site L) (r₀ j : ℕ)
    (o Y : SpinCutMatrix (Site L)) :
    entropyFlowTFIMResidualOperator L b K g A x r₀ j o (gaussianVectorizeEquiv _ Y) =
      ∑a,entropyFlowActualPairAction b K g A x r₀ j o Y a := by
  let hQ := hamiltonian_isHermitian L b K g
  let r := regionalExpansionScale r₀ j
  let B := spinLightConeBall b x r
  let t := Real.exp (A*(1+(r:ℝ))^4)
  let hp := fun a : B×Fin 3=>pauliProposals_isHermitian L (a.1.val,a.2)
  let p := exteriorTFIMRegionalProposal L B
  let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  let X := regionalResidualIterate Φ o j
  change entropyFlowEuclideanStep hQ p t X (gaussianVectorizeEquiv _ Y)=_
  rw [entropyFlowEuclideanStep_apply hQ p hp t (Real.exp_pos _).le X Y,
    entropyFlowRegionalStep_actual_pairs hQ p hp t (Real.exp_pos _).le X Y,map_sum]
  rfl

set_option maxHeartbeats 650000 in
theorem entropyFlow_actual_trajectory_entropy_derivative
    (L : ℕ) (b : Boundary) (K g A : ℝ) {q : Type*} [Fintype q]
    (i : q→Site L) (r₀ : ℕ) (X : q→SpinCutMatrix (Site L))
    (F : ExteriorSpinHilbert (Site L)×ExteriorSpinHilbert (Site L)→ℝ)
    (Y Ω : ℝ→ExteriorSpinHilbert (Site L)) {s : Set ℝ} {t : ℝ}
    (D : (ExteriorSpinHilbert (Site L)×ExteriorSpinHilbert (Site L))→L[ℝ]ℝ)
    (hD : HasFDerivAt F D (Y t,Ω t)) :
    let hQ := hamiltonian_isHermitian L b K g
    let o x := entropyFlowCenter hQ (X x)
    let T x j := entropyFlowTFIMResidualOperator L b K g A (i x) r₀ j (o x)
    let W := entropyFlowEuclideanRotation (entropyFlowRotation hQ (∑x,X x))
    let G := entropyFlowTFIMExactGenerator L b K g A i r₀ X
    let Y' u := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm (Y u)
    let Ω' u := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm (Ω u)
    let δ x j a := D (entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (Y' t) a,
                      entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (Ω' t) a)
    (∀x,Summable (T x)) →
    HasDerivWithinAt Y (G (Y t)) s t →
    HasDerivWithinAt Ω (G (Ω t)) s t →
    D (W (Y t),W (Ω t))=0 →
    HasDerivWithinAt (fun u=>F (Y u,Ω u)) (∑x,∑'j,∑a,δ x j a) s t := by
  intro hQ o T W G Y' Ω' δ hT hY hΩ hRot
  obtain ⟨h,_⟩ := entropyFlow_derivative_of_operator_series F Y Ω T W hT D hD hY hΩ hRot
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  have hPairs (x : q) (j : ℕ) :
      (T x j (Y t),T x j (Ω t)) =
        ∑a : regionalPairIndex L,(entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (Y' t) a,
          entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (Ω' t) a) := by
    have hYeq : Y t=v (Y' t) := (v.apply_symm_apply _).symm
    have hΩeq : Ω t=v (Ω' t) := (v.apply_symm_apply _).symm
    apply Prod.ext
    · simp only [Prod.fst_sum]
      conv_lhs => rw [hYeq]
      exact entropyFlow_actualResidual_apply_eq_sum_pairs L b K g A (i x) r₀ j (o x) (Y' t)
    · simp only [Prod.snd_sum]
      conv_lhs => rw [hΩeq]
      exact entropyFlow_actualResidual_apply_eq_sum_pairs L b K g A (i x) r₀ j (o x) (Ω' t)
  convert h using 1
  exact (entropyFlow_derivative_expand_finite_pairs D _ _ hPairs).symm

end TFIMCKG
