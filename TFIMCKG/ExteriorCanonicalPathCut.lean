module
public import TFIMCKG.ExteriorCanonicalQuarticPrefix
public import TFIMCKG.ExteriorCommonClockPath

/-! The chosen spatial cut on a path is continuous and skew at each time:
it keeps the exact full-volume Gibbs center and the same finite set of
scales all along the path. No flow-locality theorem is invoked. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

theorem exterior_cut_hamiltonian_path_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} (E : Finset (Finset ι)) (W : Finset ι) (K g : ℝ→ℝ)
    (hK : ContinuousOn K I) (hg : ContinuousOn g I) :
    ContinuousOn (fun s=>spinInteriorHamiltonian E W (K s) (g s)) I := by
  unfold spinInteriorHamiltonian cutBondTerm cutFieldTerm
  apply ContinuousOn.add
  · apply continuousOn_finsetSum
    intro e _
    exact (Complex.continuous_ofReal.comp_continuousOn hK.neg).smul continuousOn_const
  · apply continuousOn_finsetSum
    intro x _
    exact (Complex.continuous_ofReal.comp_continuousOn hg.neg).smul continuousOn_const

theorem exterior_hamiltonian_path_continuous (L : ℕ) (b : Boundary) {I : Set ℝ}
    (K g : ℝ→ℝ) (hK : ContinuousOn K I) (hg : ContinuousOn g I) :
    ContinuousOn (fun s=>hamiltonian L b (K s) (g s)) I := by
  have h (s : ℝ) : spinInteriorHamiltonian (bonds L b) Finset.univ (K s) (g s)=
      hamiltonian L b (K s) (g s) := by
    rw [hamiltonian_eq_spinCut_sum]
    simp [spinInteriorHamiltonian,Finset.subset_univ]
  exact (exterior_cut_hamiltonian_path_continuous (bonds L b) Finset.univ K g hK hg).congr
    (fun s _=>(h s).symm)

theorem exterior_approx_source_continuous_on
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {I : Set ℝ}
    (Q : ℝ→Matrix n n ℂ) (X : ℝ→Matrix n n ℂ) (c : ℝ→ℝ)
    (hQ : ∀s,(Q s).IsHermitian) (hQc : ContinuousOn Q I)
    (hX : ContinuousOn X I) (hc : ContinuousOn c I) :
    ContinuousOn (fun s=>exteriorApproxGibbsSource (Q s) (X s) (c s)) I := by
  let D (s : ℝ) := gibbsSourceScreen (Q s) (X s)-(c s:ℂ) • (1:Matrix n n ℂ)
  have hD : ContinuousOn D I := (exterior_screen_continuous_on Q X hQ hQc hX).sub
    ((Complex.continuous_ofReal.comp_continuousOn hc).smul continuousOn_const)
  change ContinuousOn (fun s=>(-1/4:ℂ) •
    (exteriorMultiplier true (D s)+exteriorMultiplier false (D s))) I
  exact ContinuousOn.const_smul (((exterior_multiplier_continuous true).comp_continuousOn hD).add
    ((exterior_multiplier_continuous false).comp_continuousOn hD)) (-1/4:ℂ)

theorem exterior_tfim_canonical_cut_path (L : ℕ) (b : Boundary) {I : Set ℝ}
    (K g : ℝ→ℝ) (k : ℝ) (i : Site L) (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D)
    (ℓ : ℕ) (X : ℝ→SpinCutMatrix (Site L)) (hX : ContinuousOn X I)
    (hXH : ∀s∈I,(X s).IsHermitian) (hK : ContinuousOn K I) (hg : ContinuousOn g I) :
    let V s := exteriorPhysicalQuarticCutApprox L b (K s) (g s) k i R₀ hR₀ D hD ℓ (X s)
    ContinuousOn V I ∧ ∀s∈I, star (V s)=-V s := by
  intro V
  let r := exteriorDyadicRadius R₀
  let B j := spinLightConeBall b i (r j)
  let Z := spinLightConeBall b i ℓ
  let Q s := hamiltonian L b (K s) (g s)
  let hQ s := hamiltonian_isHermitian L b (K s) (g s)
  let Qc s := spinInteriorHamiltonian (bonds L b) Z (K s) (g s)
  let hQc s := isHermitian_spinInteriorHamiltonian (bonds L b) Z (K s) (g s)
  let t j := Real.exp (k*(1+(r j:ℝ))^4)
  let c s := ((gibbsDensity (Q s) (hQ s)).matrix*X s).trace.re
  let S s := exteriorApproxGibbsSource (Qc s) (X s) (c s)
  let P (j m : ℕ) (s : ℝ) := exteriorDoubledHeatEuclidean (hQc s)
    (exteriorTFIMRegionalProposal L (B (min m j))) (t (min m j))
  let N := exteriorQuarticCutIndex R₀ hR₀ D hD ℓ
  let T (j : ℕ) (s : ℝ) := purificationTransportTerm (S s) (fun m=>P j m s) j
  have hQccon : ContinuousOn Qc I :=
    exterior_cut_hamiltonian_path_continuous (bonds L b) Z K g hK hg
  have hQcon : ContinuousOn Q I := exterior_hamiltonian_path_continuous L b K g hK hg
  have hc : ContinuousOn c I := by
    change ContinuousOn (fun s=>(gibbsState (Q s) (hQ s)*X s).trace.re) I
    exact Complex.continuous_re.comp_continuousOn
      ((Matrix.traceLinearMap (n:=SpinConfig (Site L)) (R:=ℂ) (α:=ℂ)).toContinuousLinearMap.continuous.comp_continuousOn
        ((exterior_gibbs_state_continuous_on Q hQ hQcon).mul hX))
  have hScont : ContinuousOn S I := exterior_approx_source_continuous_on Qc X c hQc hQccon hX hc
  have hp (j : ℕ) (u : B j×Fin 3) :
      (exteriorTFIMRegionalProposal L (B j) u).IsHermitian := pauliProposals_isHermitian L _
  have hn (j : ℕ) (u : B j×Fin 3) :
      ‖exteriorTFIMRegionalProposal L (B j) u‖≤1 := norm_pauliProposals_spectral_le ..
  have hPcont (j m : ℕ) : ContinuousOn (P j m) I :=
    exterior_heat_continuous_on Qc hQc hQccon _ (hp _) (hn _) _ (Real.exp_pos _).le
  have hPstar (s : ℝ) (j m : ℕ) : star (P j m s)=P j m s :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (exteriorDoubledHeatEuclidean_symmetric (hQc s) _ (hp _) (hn _) _)
  have hTc (j : ℕ) : ContinuousOn (T j) I :=
    exterior_transport_term_continuous_on S (P j) hScont (hPcont j) j
  have hTs (s : ℝ) (hs : s∈I) (j : ℕ) : star (T j s)=-T j s :=
    purificationTransportTerm_star (S s) (fun m=>P j m s)
      (exterior_approx_source_selfadjoint (hQc s) (X s) (hXH s hs) (c s))
      (hPstar s j) j
  constructor
  · change ContinuousOn (fun s=>∑ j∈Finset.range N,T j s) I
    exact continuousOn_finsetSum _ fun j _=>hTc j
  · intro s hs
    change star (∑ j∈Finset.range N,T j s)=-(∑ j∈Finset.range N,T j s)
    rw [show star (∑ j∈Finset.range N,T j s)=∑ j∈Finset.range N,star (T j s)
      from map_sum ContinuousLinearMap.adjoint _ _]
    simp only [hTs s hs,Finset.sum_neg_distrib]

end TFIMCKG
