module
public import TFIMCKG.EntropyFlowActualDerivativeBound
public import TFIMCKG.EntropyFlowProductAnchorIntegration

/-! Uniform derivative on the true V_τ Y₀ trajectory and integration
from the maximally mixed reference. This is downstream of the physical
regional scale budgets, not an assertion of those budgets. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

private theorem entropyFlow_exactGenerator_isSkew (L : ℕ) (b : Boundary) (K g A : ℝ)
    {q : Type*} [Fintype q] (i : q→Site L) (r₀ : ℕ) (X : q→SpinCutMatrix (Site L))
    (hX : ∀x,(X x).IsHermitian) :
    star (entropyFlowTFIMExactGenerator L b K g A i r₀ X)=-entropyFlowTFIMExactGenerator L b K g A i r₀ X := by
  let hQ := hamiltonian_isHermitian L b K g
  let T (x : q) : EntropyFlowSpinOp L := ∑'j,entropyFlowTFIMResidualOperator L b K g A (i x) r₀ j
    (entropyFlowCenter hQ (X x))
  let W := entropyFlowEuclideanRotation (entropyFlowRotation hQ (∑x,X x))
  have hT (x : q) : star (T x)=-T x := entropyFlowTFIMResidualSeries_skew L b K g A (i x) r₀ _
    (entropyFlowCenter_hermitian hQ (hX x))
  have hXsum : (∑x,X x).IsHermitian := by
    change (∑x,X x)ᴴ=∑x,X x
    simp only [Matrix.conjTranspose_sum,fun x=>(hX x).eq]
  have hW : star W=-W := entropyFlowEuclideanRotation_skew _ (entropyFlowRotation_skew hQ hXsum)
  change star ((∑x,T x)+W)=-((∑x,T x)+W)
  rw [show star ((∑x,T x)+W)=star (∑x,T x)+star W from map_add ContinuousLinearMap.adjoint _ _,
    show star (∑x,T x)=∑x,star (T x) from map_sum ContinuousLinearMap.adjoint _ _,
    hW,neg_add]
  congr 1
  simp only [hT,Finset.sum_neg_distrib]

/-- Read the zero-coupling reference without rewriting a dependent matrix path. -/
private theorem entropyFlow_reference_eq_zero (L : ℕ) (b : Boundary)
    (k g : ℝ) (hk : k=0) (hg : g=0) :
    gibbsSqrt (hamiltonian L b k g) (hamiltonian_isHermitian L b k g)=
      gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0) := by
  subst k
  subst g
  rfl

set_option maxHeartbeats 500000 in
theorem entropyFlow_actual_path_anchored_entropy
    (Z₁ Z₂ : ℕ→ℝ) (hZ₁ : ∀j,0≤Z₁ j) (hZ₂ : ∀j,0≤Z₂ j)
    (hZ : Summable (fun j=>Z₁ j*Z₂ j)) (c Cp : ℝ) (hc : 0≤c)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℕ) (b : Boundary) (K g : ℝ→ℝ) (A U : ℝ)
    (V : ℝ→EntropyFlowSpinOp L),0≤U → entropyFlowLRBothPolynomial L b V U →
    ∀ {q : Type} [Fintype q] (i : q→Site L) (m r₀ : ℕ) (X : q→ℝ→SpinCutMatrix (Site L)),
    (∀y,(Finset.univ.filter (fun x : q=>i x=y)).card≤m) →
    (∀t∈Icc (0:ℝ) 1,∀x,(X x t).IsHermitian) → K 0=0 → g 0=0 → V 0=1 →
    let Q t := hamiltonian L b (K t) (g t)
    let hQ t := hamiltonian_isHermitian L b (K t) (g t)
    let Ω t := gibbsSqrt (Q t) (hQ t)
    let o x t := entropyFlowCenter (hQ t) (X x t)
    let T x t j := entropyFlowTFIMResidualOperator L b (K t) (g t) A (i x) r₀ j (o x t)
    let G t := entropyFlowTFIMExactGenerator L b (K t) (g t) A i r₀ (fun x=>X x t)
    let H t j x := regionalEntropyScaleH b (K t) (g t) A r₀ j (i x)
    let B t j x := regionalEntropyScaleC b (K t) (g t) A r₀ j (fun _=>o x t) (i x)
    (∀t∈Icc (0:ℝ) 1,∀x,Summable (T x t)) →
    (∀t∈Icc (0:ℝ) 1,HasDerivWithinAt V (G t*V t) (Icc 0 1) t ∧
      (star (V t)*V t=1 ∧ V t*star (V t)=1) ∧
      V t (gaussianVectorizeEquiv _ (Ω 0))=gaussianVectorizeEquiv _ (Ω t)) →
    (∀ t∈Icc (0:ℝ) 1,∀ j x s,regionalEntropyHSBound b (i x) (K t) (g t) 4 false
      (H t j x) ((1+|s|)^4*Z₁ j) s) →
    (∀ t∈Icc (0:ℝ) 1,∀ j x s,regionalEntropyHSBound b (i x) (K t) (g t) 4 true
      (B t j x) ((1+|s|)^4*Z₂ j) s) →
    ∀Y₀ : SpinCutMatrix (Site L),Y₀.IsHermitian → ‖gaussianVectorizeEquiv _ Y₀‖=1 →
    ∀t∈Icc (0:ℝ) 1,
    let Y t := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm (V t (gaussianVectorizeEquiv _ Y₀))
    squaredTransportEntropy (Y t) (Ω t)≤(Cp+t*((m:ℝ)*C*(1+max 1 U)^2))*
      excitationTransportedNumber (entropyFlowProductFrame L) Y₀ := by
  obtain ⟨C,hC,hStep⟩ := entropyFlow_actual_derivative_bound_of_uniform_scales Z₁ Z₂ hZ₁ hZ₂ hZ c hc hCDL
  refine ⟨C,hC,?_⟩
  intro L b K g A U V hU hVL q _ i m r₀ X hm hX hK0 hg0 hV0 Q hQ Ω o T G H B hSumm hV hH hB Y₀ hY₀ hYn t ht Y
  let E := ExteriorSpinHilbert (Site L)
  let J := entropyFlowHilbertStar (SpinConfig (Site L))
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  let Yv (s : ℝ) := V s (v Y₀)
  let Ωv (s : ℝ) := v (Ω s)
  let I := Icc (0:ℝ) 1
  have hVs (s : ℝ) (hs : s∈I) := (hV s hs).1
  have hVu (s : ℝ) (hs : s∈I) := (hV s hs).2.1
  have hVΩ (s : ℝ) (hs : s∈I) := (hV s hs).2.2
  have hG (s : ℝ) (hs : s∈I) : star (G s)=-G s :=
    entropyFlow_exactGenerator_isSkew L b (K s) (g s) A i r₀ _ (hX s hs)
  have hGJ (s : ℝ) (hs : s∈I) (z : E) : J (G s z)=G s (J z) :=
    entropyFlow_exactGenerator_commutes_star L b (K s) (g s) A i r₀ _ (hX s hs) (hSumm s hs) z
  have hHer (s : ℝ) (hs : s∈I) : (Y s).IsHermitian ∧ (Ω s).IsHermitian := by
    have hstep := (entropyFlow_commutes_real_map_both J G V hV0 hVs hVu hG hGJ s hs (v Y₀)).1
    rw [show J (v Y₀)=v Y₀ by rw [entropyFlowHilbertStar_apply,hY₀.eq]] at hstep
    have hYv : v (Y s)=Yv s := v.apply_symm_apply _
    change J (Yv s)=Yv s at hstep
    rw [←hYv,entropyFlowHilbertStar_apply] at hstep
    exact ⟨v.injective hstep,(gibbsSqrt_posDef (Q s) (hQ s)).isHermitian⟩
  have hVel (z : E) (s : ℝ) (hs : s∈I) :
      HasDerivWithinAt (fun u=>V u z) (G s (V s z)) I s := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    have h := (R.hasFDerivAt.comp_hasDerivWithinAt s (hVs s hs)).clm_apply
      (hasDerivWithinAt_const s I z)
    change HasDerivWithinAt (fun u=>V u z) (G s (V s z)+V s 0) I s at h
    simpa only [map_zero,add_zero] using h
  have hΩder (s : ℝ) (hs : s∈I) : HasDerivWithinAt Ωv (G s (Ωv s)) I s := by
    have h := (hVel (Ωv 0) s hs).congr_of_mem (fun u hu=>(hVΩ u hu).symm) hs
    rwa [hVΩ s hs] at h
  have hΩ0 : Ω 0=gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0) :=
    entropyFlow_reference_eq_zero L b (K 0) (g 0) hK0 hg0
  let W (s : ℝ) (hs : s∈I) := (entropyFlowProductFrame L).trans (entropyFlowUnitaryIsometry (V s) (hVu s hs))
  have hFrame (s : ℝ) (hs : s∈I) : RegionalTransportFrame b (K s) (g s) (W s hs) (max 1 U) := by
    apply entropyFlow_product_initialized_RegionalTransportFrame b (K s) (g s) V U hs hVL (hVu s hs)
    rw [←hΩ0]
    exact hVΩ s hs
  have hNumber (s : ℝ) (hs : s∈I) :
      excitationTransportedNumber (W s hs) (Y s)=excitationTransportedNumber (entropyFlowProductFrame L) Y₀ := by
    have hInv : star (V s) (V s (v Y₀))=v Y₀ :=
      congrArg (fun (F : EntropyFlowSpinOp L)=>F (v Y₀)) (hVu s hs).1
    rw [entropyFlowProductNumber_eq_pullback (V s) (hVu s hs) (Y s)]
    have he : v (Y s)=V s (v Y₀) := v.apply_symm_apply _
    rw [he,hInv,v.symm_apply_apply]
  have hD (s : ℝ) (hs : s∈I) :
      ∃δ : ℝ,HasDerivWithinAt (fun t=>squaredTransportEntropy (Y t) (Ω t)) δ I s ∧
      δ≤((m:ℝ)*C*(1+max 1 U)^2)*excitationTransportedNumber (entropyFlowProductFrame L) Y₀ := by
    have hYvs : ‖Yv s‖=1 := by
      change ‖entropyFlowUnitaryIsometry (V s) (hVu s hs) (v Y₀)‖=1
      exact (LinearIsometryEquiv.norm_map _ _).trans hYn
    let Y' (u : ℝ) := v.symm (Yv u)
    let Ω' (u : ℝ) := v.symm (Ωv u)
    have hY' (u : ℝ) : Y' u=Y u := rfl
    have hΩ' (u : ℝ) : Ω' u=Ω u := v.symm_apply_apply _
    have hHer' (u : ℝ) (hu : u∈I) : (Y' u).IsHermitian ∧ (Ω' u).IsHermitian := by
      rw [hY',hΩ']
      exact hHer u hu
    obtain ⟨δ,hδ,hδu⟩ := hStep L b (K s) (g s) A (max 1 U) (W s hs)
      (zero_le_one.trans (le_max_left _ _)) (hFrame s hs) i m r₀ (fun x=>X x s) hm (hX s hs)
      Yv Ωv I s hHer' hs hYvs (hΩ' s) (hSumm s hs)
      (hVel (v Y₀) s hs) (hΩder s hs) (hH s hs) (hB s hs)
    have hFun : (fun u=>squaredTransportEntropy (Y' u) (Ω' u))=
        (fun u=>squaredTransportEntropy (Y u) (Ω u)) :=
      funext (fun u=>congrArg₂ squaredTransportEntropy (hY' u) (hΩ' u))
    have hδ' : HasDerivWithinAt (fun u=>squaredTransportEntropy (Y' u) (Ω' u)) δ I s := hδ
    rw [hFun] at hδ'
    have hδu' : δ≤((m:ℝ)*C*(1+max 1 U)^2)*excitationTransportedNumber (W s hs) (Y' s) := hδu
    rw [hY',hNumber s hs] at hδu'
    exact ⟨δ,hδ',hδu'⟩
  classical
  let δ (s : ℝ) := if hs : s∈I then (hD s hs).choose else 0
  have hδ (s : ℝ) (hs : s∈I) := (hD s hs).choose_spec
  have hY0 : Y 0=Y₀ := by
    change v.symm (V 0 (v Y₀))=_
    rw [hV0,one_apply_eq_self,v.symm_apply_apply]
  have hN (s : ℝ) (hs : s∈I) : δ s≤((m:ℝ)*C*(1+max 1 U)^2)*
      excitationTransportedNumber (entropyFlowProductFrame L) (Y 0) := by
    rw [hY0]
    simpa only [δ,dite_eq_left hs] using (hδ s hs).2
  have hh (s : ℝ) (hs : s∈I) : HasDerivWithinAt (fun u=>squaredTransportEntropy (Y u) (Ω u)) (δ s) I s := by
    simpa only [δ,dite_eq_left hs] using (hδ s hs).1
  have hf := entropyFlow_integrate_product_anchor b Cp ((m:ℝ)*C*(1+max 1 U)^2)
    hProd Y Ω (by rw [hY0];exact hY₀) (by rw [hY0];exact hYn) hΩ0 δ hh hN t ht
  rwa [hY0] at hf

end TFIMCKG
