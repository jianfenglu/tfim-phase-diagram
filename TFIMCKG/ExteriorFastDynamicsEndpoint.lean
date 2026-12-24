module
public import TFIMCKG.ExteriorCanonicalPathCut
public import TFIMCKG.ExteriorPhysicalStretch

/-! One concrete fast-dynamics input: exact Gibbs-vector transport by the
literal TFIM dyadic generator, with continuous skew same-collar approximants.
This is the static spatial-cut and ODE part of Proposition 5.5. It does not
assert a log-Sobolev inequality or a Lieb–Robinson bound for the flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

/-- Exponential sensitivity bound for each local derivative source on the
true TFIM path, including every Hermitian exterior tilt with no norm cap.
The constants are supplied jointly along the path and across its sources. -/
def exteriorTFIMPathLPPL (L : ℕ) (b : Boundary) (K g : ℝ→ℝ)
    {q : Type*} (i : q→Site L) (R₀ : ℕ)
    (X : q→ℝ→SpinCutMatrix (Site L)) (F a : ℝ) : Prop :=
  ∀ s∈Icc (0:ℝ) 1, ∀ x j,
    let r := exteriorDyadicRadius R₀ j
    let B := spinLightConeBall b (i x) r
    let e := exteriorRegisterReindex (spinRegisterSplit B)
    let Q := hamiltonian L b (K s) (g s)
    let hQ := hamiltonian_isHermitian L b (K s) (g s)
    exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ) (e (X x s))
      (F*Real.exp (-a*(r:ℝ)))

set_option maxHeartbeats 1600000 in
theorem exterior_tfim_fast_dynamics_endpoint (L : ℕ) (b : Boundary) (K g : ℝ→ℝ)
    {q : Type*} [Fintype q] (i : q→Site L) (R₀ : ℕ) (hR₀ : 0<R₀)
    (M k F a : ℝ) (hM : 0≤M) (hk₀ : 0≤k) (hF : 0≤F) (ha : 0<a)
    (X : q→ℝ→SpinCutMatrix (Site L))
    (hK : ContinuousOn K (Icc (0:ℝ) 1)) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hXc : ∀ x, ContinuousOn (X x) (Icc (0:ℝ) 1))
    (hXH : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, (X x s).IsHermitian)
    (hX : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, X x s∈spinCutAlgebra (spinLightConeBall b (i x) R₀:Set _))
    (hXn : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, ‖X x s‖≤1)
    (hKg : ∀s∈Icc (0:ℝ) 1,max |K s| |g s|≤M)
    (hk : ∀s∈Icc (0:ℝ) 1,exteriorThermalHeatRate (K s) (g s)≤k)
    (hDer : ∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun s=>hamiltonian L b (K s) (g s)) (∑x,X x s) s)
    (hLPPL : exteriorTFIMPathLPPL L b K g i R₀ X F a) :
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
    (∀x,ContinuousOn (Tx x) (Icc (0:ℝ) 1)) ∧
    (∀ (x : q), ∀ s∈Icc (0:ℝ) 1,star (Tx x s)=-Tx x s) ∧
    ContinuousOn T (Icc (0:ℝ) 1) ∧
    (∃ U : ℝ→(ExteriorSpinHilbert (Site L)→L[ℂ]ExteriorSpinHilbert (Site L)),
      U 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s ∧
      star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s) ∧
    ∃ C c D : ℝ, 0<C ∧ 0<c ∧ ∃ hD : 2≤D, ∀ x (ℓ : ℕ),
      let V s := exteriorPhysicalQuarticCutApprox L b (K s) (g s) k (i x) R₀ hR₀ D
        ((show (1:ℝ)≤2 by norm_num).trans hD) ℓ (X x s)
      ContinuousOn V (Icc (0:ℝ) 1) ∧ ∀s∈Icc (0:ℝ) 1,
        star (V s)=-V s ∧
        exteriorDoubledLocalCLM (spinLightConeBall b (i x) ℓ:Set _) (V s) ∧
        ‖Tx x s-V s‖≤C*Real.exp (-c*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))) := by
  intro Q hQ r B S t P Tx T Ω
  obtain ⟨hTx,hTxstar,hT,hU⟩ := exterior_tfim_common_clock_path L b K g i R₀ hR₀ k F a
    hF ha X hXH hX hXn hXc hk hDer hLPPL
  refine ⟨hTx,hTxstar,hT,hU,?_⟩
  obtain ⟨C,c,D,hC,hc,hD,hCut⟩ :=
    exterior_tfim_transport_stretched_cut M k F a hM hk₀ hF ha R₀ hR₀
  refine ⟨C,c,D,hC,hc,hD,?_⟩
  intro x ℓ V
  obtain ⟨hVc,hVs⟩ := exterior_tfim_canonical_cut_path L b K g k (i x) R₀ hR₀ D
    ((show (1:ℝ)≤2 by norm_num).trans hD) ℓ (X x) (hXc x) (hXH x) hK hg
  refine ⟨hVc,fun s hs=>⟨hVs s hs,?_⟩⟩
  exact hCut (K s) (g s) (hKg s hs) (hk s hs) L b (i x) (X x s)
    (hXH x s hs) (hX x s hs) (hXn x s hs) ℓ (hLPPL s hs x)

end TFIMCKG
