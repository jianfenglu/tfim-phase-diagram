module
public import TFIMCKG.ExteriorLRCommonCutFlow

/-! Volume-uniform, two-way flow locality along the exact finite-volume
noncommuting Gaussian CKG Gibbs-vector unitary. The supplier is the
arbitrary-exterior LPPL envelope of the existing fast path theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 2500000 in
theorem exterior_tfim_gibbs_flow_locality
    (m R₀ : ℕ) (hR₀ : 0<R₀) (M k F a : ℝ)
    (hM : 0≤M) (hk₀ : 0≤k) (hF : 0≤F) (ha : 0<a) :
    ∃ C₀ α : ℝ,0≤C₀ ∧ 0<α ∧ ∀ (L : ℕ) (b : Boundary) (K g : ℝ→ℝ)
      {q : Type} [Fintype q] (i : q→Site L)
      (X : q→ℝ→SpinCutMatrix (Site L)),
      (∀v,(Finset.univ.filter (fun x:q=>i x=v)).card≤m) →
      ContinuousOn K (Icc (0:ℝ) 1) → ContinuousOn g (Icc (0:ℝ) 1) →
      (∀ x, ContinuousOn (X x) (Icc (0:ℝ) 1)) →
      (∀ (x : q), ∀ s∈Icc (0:ℝ) 1, (X x s).IsHermitian) →
      (∀ (x : q), ∀ s∈Icc (0:ℝ) 1, X x s∈spinCutAlgebra (spinLightConeBall b (i x) R₀:Set _)) →
      (∀ (x : q), ∀ s∈Icc (0:ℝ) 1, ‖X x s‖≤1) →
      (∀s∈Icc (0:ℝ) 1,max |K s| |g s|≤M) →
      (∀s∈Icc (0:ℝ) 1,exteriorThermalHeatRate (K s) (g s)≤k) →
      (∀s∈Icc (0:ℝ) 1,HasDerivAt (fun s=>hamiltonian L b (K s) (g s)) (∑x,X x s) s) →
      exteriorTFIMPathLPPL L b K g i R₀ X F a →
      let Q s := hamiltonian L b (K s) (g s)
      let hQ s := hamiltonian_isHermitian L b (K s) (g s)
      let r := exteriorDyadicRadius R₀
      let B x j := spinLightConeBall b (i x) (r j)
      let S x s := exteriorNormalizedGibbsSource (hQ s) (X x s)
      let t j := Real.exp (k*(1+(r j:ℝ))^4)
      let P x j s := exteriorDoubledHeatEuclidean (hQ s) (exteriorTFIMRegionalProposal L (B x j)) (t j)
      let Tx x s := ∑' j,purificationTransportTerm (S x s) (fun j=>P x j s) j
      let T s := ∑x,Tx x s
      let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (Q s) (hQ s))
      ∃ U : ℝ→ExteriorLROp (Site L),U 0=1 ∧
        (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s ∧
          star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s) ∧
        exteriorLRBothOrientations L b U C₀ α := by
  obtain ⟨C,c,D,hC,hc,hD,hCut⟩ := exterior_tfim_transport_stretched_cut M k F a hM hk₀ hF ha R₀ hR₀
  have hDp : 0<D := by linarith
  let hD₁ : 1≤D := (show (1:ℝ)≤2 by norm_num).trans hD
  let κ := c/Real.sqrt (Real.sqrt D)
  have hκ : 0<κ := by unfold κ; positivity
  obtain ⟨C₀,hC₀,hBoth⟩ := exterior_tfim_lr_flow_of_common_cuts m C κ hC.le hκ
  refine ⟨C₀,κ/4,hC₀,by positivity,?_⟩
  intro L b K g q _ i X hMult hK hg hXc hXH hX hXn hKg hk hDer hLPPL
    Q hQ r B S t P Tx T Ω
  obtain ⟨hTx,hTxs,hT,U,hU0,hU⟩ :=
    exterior_tfim_common_clock_path L b K g i R₀ hR₀ k F a hF ha X hXH hX hXn hXc hk hDer hLPPL
  refine ⟨U,hU0,hU,?_⟩
  let V x l s := exteriorPhysicalQuarticCutApprox L b (K s) (g s) k (i x) R₀ hR₀ D hD₁ l (X x s)
  have hV0 (x : q) (s : ℝ) : V x 0 s=0 :=
    exterior_lr_physical_quartic_cut_zero L b (K s) (g s) k (i x) R₀ hR₀ D hD₁ (X x s)
  have hVcs (x : q) (l : ℕ) : ContinuousOn (V x l) (Icc (0:ℝ) 1) ∧
      ∀s∈Icc (0:ℝ) 1,star (V x l s)=-V x l s :=
    exterior_tfim_canonical_cut_path L b K g k (i x) R₀ hR₀ D hD₁ l (X x)
      (hXc x) (hXH x) hK hg
  have hAlign (l : ℕ) : (-c)*Real.sqrt (Real.sqrt ((l:ℝ)/D))=
      -κ*Real.sqrt (Real.sqrt (l:ℝ)) := by
    rw [Real.sqrt_div (by positivity : 0≤(l:ℝ)),
      Real.sqrt_div (Real.sqrt_nonneg (l:ℝ))]
    unfold κ
    have hd : Real.sqrt (Real.sqrt D)≠0 := ne_of_gt (by positivity)
    field_simp [hd]
  have hvl (x : q) (l : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      exteriorDoubledLocalCLM (spinLightConeBall b (i x) l:Set _) (V x l s) ∧
      ‖Tx x s-V x l s‖≤C*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ))) := by
    have hh := hCut (K s) (g s) (hKg s hs) (hk s hs) L b (i x) (X x s)
      (hXH x s hs) (hX x s hs) (hXn x s hs) l (hLPPL s hs x)
    exact ⟨hh.1, by rw [←hAlign]; exact hh.2⟩
  exact hBoth L b i U Tx V hMult hU0 (fun s hs=>(hU s hs).1)
    (fun s hs=>⟨(hU s hs).2.1,(hU s hs).2.2.1⟩) hTx hTxs hV0
    (fun x l=>(hVcs x l).1) (fun x l=>(hVcs x l).2)
    (fun x l s hs=>(hvl x l s hs).1) (fun x l s hs=>(hvl x l s hs).2)

end TFIMCKG
