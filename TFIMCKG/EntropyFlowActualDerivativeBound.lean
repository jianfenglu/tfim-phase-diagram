module
public import TFIMCKG.EntropyFlowFunctionalDerivative
public import TFIMCKG.EntropyFlowDerivativeActualPairs
public import TFIMCKG.EntropyFlowCDLContract
public import TFIMCKG.EntropyFlowUniformDerivativeScaleSum
import all TFIMCKG.RegionalEntropyPairScales

/-! Actual derivative on the prescribed V-flow, with the same physical
H/C decomposition used in the scale estimates. Only the uniformly
summable endpoint envelopes and the external CDL C.3 bound enter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

private theorem entropyFlow_actual_H_isHermitian (L : ℕ) (b : Boundary) (K g A : ℝ)
    (x : Site L) (r₀ j : ℕ) (a : regionalPairIndex L) :
    (regionalEntropyScaleH b K g A r₀ j x a).IsHermitian := by
  unfold regionalEntropyScaleH tfimRegionalH
  exact entropyHermitianKrausList_isHermitian _ _ a

private theorem entropyFlow_actual_C_isSkew (L : ℕ) (b : Boundary) (K g A : ℝ)
    (x : Site L) (r₀ j : ℕ) (o : SpinCutMatrix (Site L)) (ho : o.IsHermitian)
    (a : regionalPairIndex L) :
    let C := regionalEntropyScaleC b K g A r₀ j (fun _=>o) x a
    Cᴴ=-C := by
  let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  let O := regionalResidualIterate Φ o j
  let hQ := hamiltonian_isHermitian L b K g
  have hO : O.IsHermitian := residualHermitian b K g A x r₀ o ho j
  have hH := entropyFlow_actual_H_isHermitian L b K g A x r₀ j a
  change (entropyTransportPartner (entropyFlowSourcePartner hQ O)
    (regionalEntropyScaleH b K g A r₀ j x a))ᴴ=_
  exact entropyTransportPartner_conjTranspose (entropyPartnerFilter_isHermitian hQ hO) hH

set_option maxHeartbeats 1100000 in
theorem entropyFlow_actual_derivative_bound_of_uniform_scales
    (Z₁ Z₂ : ℕ→ℝ) (hZ₁ : ∀j,0≤Z₁ j) (hZ₂ : ∀j,0≤Z₂ j)
    (hZ : Summable (fun j=>Z₁ j*Z₂ j)) (c : ℝ) (hc : 0≤c) (hCDL : EntropyFlowCDLSinglePairBound c) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℕ) (b : Boundary) (K g A U : ℝ)
      (W : TFIMExcitationFrame L),0≤U → RegionalTransportFrame b K g W U →
    ∀ {q : Type} [Fintype q] (i : q→Site L) (m r₀ : ℕ) (X : q→SpinCutMatrix (Site L)),
    (∀y,(Finset.univ.filter (fun x : q=>i x=y)).card≤m) →
    (∀x,(X x).IsHermitian) →
    ∀ (Y Ω : ℝ→ExteriorSpinHilbert (Site L)) (s : Set ℝ) (τ : ℝ),
    let hQ := hamiltonian_isHermitian L b K g
    let o x := entropyFlowCenter hQ (X x)
    let G := entropyFlowTFIMExactGenerator L b K g A i r₀ X
    let T x j := entropyFlowTFIMResidualOperator L b K g A (i x) r₀ j (o x)
    let YY t := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm (Y t)
    let OO t := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm (Ω t)
    let H j x := regionalEntropyScaleH b K g A r₀ j (i x)
    let B j x := regionalEntropyScaleC b K g A r₀ j (fun _=>o x) (i x)
    (∀t∈s,(YY t).IsHermitian ∧ (OO t).IsHermitian) → τ∈s → ‖Y τ‖=1 →
    OO τ=gibbsSqrt (hamiltonian L b K g) hQ →
    (∀x,Summable (T x)) →
    HasDerivWithinAt Y (G (Y τ)) s τ →
    HasDerivWithinAt Ω (G (Ω τ)) s τ →
    (∀ j x t,regionalEntropyHSBound b (i x) K g 4 false (H j x) ((1+|t|)^4*Z₁ j) t) →
    (∀ j x t,regionalEntropyHSBound b (i x) K g 4 true (B j x) ((1+|t|)^4*Z₂ j) t) →
    ∃ δ : ℝ,HasDerivWithinAt (fun t=>squaredTransportEntropy (YY t) (OO t)) δ s τ ∧
      δ≤(m:ℝ)*C*(1+U)^2*excitationTransportedNumber W (YY τ) := by
  classical
  obtain ⟨D₀,hD₀,hBudget⟩ := entropyFlow_abs_sum_of_uniform_pair_scales Z₁ Z₂ hZ₁ hZ₂ hZ
  refine ⟨c*D₀,mul_nonneg hc hD₀,?_⟩
  intro L b K g A U W hU hW q _ i m r₀ X hm hX Y Ω s τ hQ o G T YY OO H B hHer hτ hN hΩ hT hY hO hH hB
  let n := SpinConfig (Site L)
  let M := SpinCutMatrix (Site L)
  let V := ExteriorSpinHilbert (Site L)
  let v := gaussianVectorizeEquiv n
  let E : V→L[ℝ]M := (v.symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  let E₂ : (V×V)→L[ℝ](M×M) :=
    (E.comp (ContinuousLinearMap.fst ℝ V V)).prod (E.comp (ContinuousLinearMap.snd ℝ V V))
  have hPos : (OO τ).PosDef := by rw [hΩ]; exact gibbsSqrt_posDef _ hQ
  obtain ⟨D,hD⟩ := entropyFlowEntropyAmbient_hasFDerivAt (YY τ) (OO τ) hPos
  let F := entropyFlowEntropyAmbient ∘ E₂
  let D' := D.comp E₂
  have hd : HasFDerivAt F D' (Y τ,Ω τ) := hD.comp (Y τ,Ω τ) E₂.hasFDerivAt
  let R := entropyFlowRotation hQ (∑x,X x)
  let S := entropyFlowEuclideanRotation R
  have hXsum : (∑x,X x).IsHermitian := by
    change (∑x,X x)ᴴ=∑x,X x
    simp only [Matrix.conjTranspose_sum,fun x=>(hX x).eq]
  have hYτ : v (YY τ)=Y τ := v.apply_symm_apply _
  have hOτ : v (OO τ)=Ω τ := v.apply_symm_apply _
  have hRot : D' (S (Y τ),S (Ω τ))=0 := by
    have he (A : M) : E (S (v A))=R*A-A*R := by
      change v.symm (entropyFlowEuclideanRotation R (v A))=_
      rw [entropyFlowEuclideanRotation_apply,v.symm_apply_apply]
    change D (E (S (Y τ)),E (S (Ω τ)))=0
    rw [←hYτ,←hOτ,he,he]
    exact entropyFlow_actual_rotation_derivative_zero hQ hXsum (hHer τ hτ).1 (hHer τ hτ).2 D hD
  have hDer := entropyFlow_actual_trajectory_entropy_derivative L b K g A i r₀ X F Y Ω D' hd hT hY hO hRot
  let e (j : ℕ) (x : q) (k : regionalPairIndex L) :=
    D (H j x k*YY τ*B j x k-B j x k*YY τ*H j x k,
      H j x k*OO τ*B j x k-B j x k*OO τ*H j x k)
  have hPairD (x : q) (j : ℕ) (k : regionalPairIndex L) :
      D' (entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (YY τ) k,
          entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (OO τ) k)=e j x k := by
    change D (v.symm (v _),v.symm (v _))=_
    rw [v.symm_apply_apply,v.symm_apply_apply]
  change HasDerivWithinAt (fun u=>F (Y u,Ω u))
    (∑x,∑'j,∑k,D' (entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (YY τ) k,
                       entropyFlowActualPairAction b K g A (i x) r₀ j (o x) (OO τ) k)) s τ at hDer
  simp only [hPairD] at hDer
  have hmN : ‖gaussianVectorizeEquiv n (YY τ)‖=1 := by rw [hYτ,hN]
  have he (j : ℕ) (x : q) (k : regionalPairIndex L) : |e j x k| ≤
      c*entropyEndpointIntegral hQ (H j x k) (YY τ)*entropyEndpointIntegral hQ (B j x k) (YY τ) := by
    have hCD := hCDL n _ hQ (YY τ) (H j x k) (B j x k) (hHer τ hτ).1 hmN
      (entropyFlow_actual_H_isHermitian L b K g A (i x) r₀ j k)
      (entropyFlow_actual_C_isSkew L b K g A (i x) r₀ j (o x)
        (entropyFlowCenter_hermitian hQ (hX x)) k) D
    unfold e
    rw [hΩ]
    exact hCD (by rw [←hΩ]; exact hD)
  obtain ⟨hs,hE⟩ := hBudget L b K g U W hU hW i m hm H B (YY τ) e c hc hH hB he
  refine ⟨(∑x,∑'j,∑k,e j x k),?_,(entropyFlow_reorder_signed_pair_bound e hs).trans ?_⟩
  · refine hDer.congr_of_mem ?_ hτ
    intro t ht
    exact (entropyFlowEntropyAmbient_of_hermitian (hHer t ht).1 (hHer t ht).2).symm
  · exact hE.trans_eq (by ring)

end TFIMCKG
