module
public import TFIMCKG.ExteriorTransportExponentialTerms
public import TFIMCKG.ExteriorSourceSuperposition
public import TFIMCKG.ExteriorUnitaryPathEndpoint
public import TFIMCKG.ExteriorPathFilterContinuity
public import TFIMCKG.ExteriorGibbsSourceDerivative
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The exact finite-volume TFIM transport along continuous noncommuting
parameter paths. The joint LPPL test is a literal arbitrary-exterior-tilt
hypothesis, not replaced by ordinary correlation decay. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Topology

theorem exterior_dyadic_rate_summable {c : ℝ} (hc : 0<c) (R₀ : ℕ) (hR₀ : 0<R₀) :
    Summable (fun j : ℕ=>Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ))) :=
  Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
    (fun j=>by exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j)

theorem exterior_transport_common_clock_series {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (R₀ : ℕ) (hR₀ : 0<R₀) (F a : ℝ) (hF : 0≤F) (ha : 0<a)
    (S : V→L[ℂ]V) (P : ℕ→(V→L[ℂ]V)) (Ω : V)
    (hS : ‖S‖≤1) (hP : ∀j,‖P j‖≤1) (hfix : ∀j,P j Ω=Ω)
    (h : ∀ j, let r := (exteriorDyadicRadius R₀ j:ℝ)
      ‖purificationTransportIterate S P (j+1)‖≤
        (F*Real.exp (-a*r)+exteriorThermalSourcePrefactor*Real.exp (-r/2))/2+
          2*‖S‖*((j:ℝ)*Real.exp (-r/2))) :
    let μ := min (a/2) (1/8)
    let C := 2*Real.exp (μ*(R₀:ℝ))+F+exteriorThermalSourcePrefactor+16
    (∀j, ‖purificationTransportTerm S P j‖≤C*Real.exp (-μ*(exteriorDyadicRadius R₀ j:ℝ))) ∧
    (∑' j, purificationTransportTerm S P j) Ω=S Ω := by
  intro μ C
  have hμ : 0<μ := lt_min (by positivity) (by norm_num)
  have hl := exterior_thermal_commutator_term_bound S P hS hP R₀ hR₀ F a hF ha h
  have hSum : Summable (purificationTransportTerm S P) :=
    ((exterior_dyadic_rate_summable hμ R₀ hR₀).mul_left C).of_norm_bounded hl
  have h₁ : Tendsto (fun j : ℕ=>Real.exp (-a*(exteriorDyadicRadius R₀ j:ℝ))) atTop (𝓝 0) :=
    (exterior_dyadic_rate_summable ha R₀ hR₀).tendsto_atTop_zero
  have h₂ : Tendsto (fun j : ℕ=>Real.exp (-(exteriorDyadicRadius R₀ j:ℝ)/2)) atTop (𝓝 0) := by
    convert (exterior_dyadic_rate_summable (show (0:ℝ)<1/2 by norm_num) R₀ hR₀).tendsto_atTop_zero using 1
    funext j
    congr 1
    ring
  have h₃ : Tendsto (fun j : ℕ=>(j:ℝ)*Real.exp (-(exteriorDyadicRadius R₀ j:ℝ)/2)) atTop (𝓝 0) := by
    have hG : Summable (fun j : ℕ=>(j:ℝ)*Real.exp (-(j:ℝ)/2)) := by
      convert (Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=1/2) (by norm_num)) using 1
      funext j
      rw [pow_one]
      congr 2
      ring
    apply (hG.of_nonneg_of_le (fun _=>by positivity) ?_).tendsto_atTop_zero
    intro j
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    have hg : (j:ℝ)≤(exteriorDyadicRadius R₀ j:ℝ) := by
      exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j
    linarith only [hg]
  have hshift : Tendsto (fun j => purificationTransportIterate S P (j+1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := (((h₁.const_mul F).add (h₂.const_mul exteriorThermalSourcePrefactor)).div_const 2).add
      (h₃.const_mul (2*‖S‖))
    simp only [mul_zero,add_zero,zero_div] at hu
    exact squeeze_zero (fun _=>norm_nonneg _) h hu
  have hA := (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  exact ⟨hl,exterior_transport_telescope_hilbert S P Ω hfix hA hSum⟩

theorem exterior_transport_term_continuous_on {A : Type*} [NormedRing A]
    {s : Set ℝ} (S : ℝ→A) (P : ℕ→ℝ→A)
    (hS : ContinuousOn S s) (hP : ∀j,ContinuousOn (P j) s) (j : ℕ) :
    ContinuousOn (fun t=>purificationTransportTerm (S t) (fun k=>P k t) j) s := by
  have h (j : ℕ) : ContinuousOn (fun t=>purificationTransportIterate (S t) (fun k=>P k t) j) s := by
    induction j with
    | zero => exact hS
    | succ j ih => exact ((hP j).mul ih).mul (hP j)
  exact ((h j).mul (hP j)).sub ((hP j).mul (h j))

set_option maxHeartbeats 1800000 in
theorem exterior_tfim_common_clock_path (L : ℕ) (b : Boundary) (K g : ℝ→ℝ)
    {q : Type*} [Fintype q] (i : q→Site L) (R₀ : ℕ) (hR₀ : 0<R₀)
    (k F a : ℝ) (hF : 0≤F) (ha : 0<a)
    (X : q→ℝ→SpinCutMatrix (Site L))
    (hXH : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, (X x s).IsHermitian)
    (hX : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, X x s ∈ spinCutAlgebra (spinLightConeBall b (i x) R₀:Set _))
    (hXn : ∀ (x : q), ∀ s∈Icc (0:ℝ) 1, ‖X x s‖≤1)
    (hXc : ∀ x, ContinuousOn (X x) (Icc (0:ℝ) 1))
    (hk : ∀ s∈Icc (0:ℝ) 1, exteriorThermalHeatRate (K s) (g s)≤k)
    (hDer : ∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun s=>hamiltonian L b (K s) (g s)) (∑x,X x s) s) :
    let Q s := hamiltonian L b (K s) (g s)
    let hQ s := hamiltonian_isHermitian L b (K s) (g s)
    let r := exteriorDyadicRadius R₀
    let B x j := spinLightConeBall b (i x) (r j)
    let e x j := exteriorRegisterReindex (spinRegisterSplit (B x j))
    let hQ' x j s := physicalEmbedding_hermitian (e x j).toStarAlgHom (hQ s)
    let S x s := exteriorNormalizedGibbsSource (hQ s) (X x s)
    let t j := Real.exp (k*(1+(r j:ℝ))^4)
    let P x j s := exteriorDoubledHeatEuclidean (hQ s) (exteriorTFIMRegionalProposal L (B x j)) (t j)
    let Tx x s := ∑' j, purificationTransportTerm (S x s) (fun j=>P x j s) j
    let T s := ∑x,Tx x s
    let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (Q s) (hQ s))
    (∀ s∈Icc (0:ℝ) 1, ∀ x j,
      exteriorTiltTestEnvelope ((e x j) (Q s)) (hQ' x j s) ((e x j) (X x s))
        (F*Real.exp (-a*(r j:ℝ)))) →
    (∀ x, ContinuousOn (Tx x) (Icc (0:ℝ) 1)) ∧
    (∀ (x : q), ∀ s∈Icc (0:ℝ) 1,star (Tx x s)=-Tx x s) ∧
    ContinuousOn T (Icc (0:ℝ) 1) ∧
    ∃ U : ℝ→(ExteriorSpinHilbert (Site L)→L[ℂ]ExteriorSpinHilbert (Site L)),
      U 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt U (T s*U s) (Icc 0 1) s ∧
      star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s := by
  intro Q hQ r B e hQ' S t P Tx T Ω hLPPL
  have hQcon : ContinuousOn Q (Icc (0:ℝ) 1) := fun s hs=>(hDer s hs).continuousAt.continuousWithinAt
  have hSc (x : q) : ContinuousOn (S x) (Icc (0:ℝ) 1) :=
    exterior_source_continuous_on Q (X x) hQ hQcon (hXc x)
  have hp (x : q) (j : ℕ) (u : B x j×Fin 3) :
      (exteriorTFIMRegionalProposal L (B x j) u).IsHermitian := pauliProposals_isHermitian L _
  have hn (x : q) (j : ℕ) (u : B x j×Fin 3) :
      ‖exteriorTFIMRegionalProposal L (B x j) u‖≤1 := norm_pauliProposals_spectral_le ..
  have hPc (x : q) (j : ℕ) : ContinuousOn (P x j) (Icc (0:ℝ) 1) :=
    exterior_heat_continuous_on Q hQ hQcon _ (hp x j) (hn x j) (t j) (Real.exp_pos _).le
  have hPn (s : ℝ) (x : q) (j : ℕ) : ‖P x j s‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction (hQ s) _ (hp x j) (hn x j) _ (Real.exp_pos _).le
  have hPstar (s : ℝ) (x : q) (j : ℕ) : star (P x j s)=P x j s :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (exteriorDoubledHeatEuclidean_symmetric (hQ s) _ (hp x j) (hn x j) (t j))
  let μ := min (a/2) (1/8)
  have hμ : 0<μ := lt_min (by positivity) (by norm_num)
  let C := 2*Real.exp (μ*(R₀:ℝ))+F+exteriorThermalSourcePrefactor+16
  have hSeries (x : q) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      (∀j,‖purificationTransportTerm (S x s) (fun j=>P x j s) j‖≤C*Real.exp (-μ*(r j:ℝ))) ∧
      Tx x s (Ω s)=S x s (Ω s) := by
    apply exterior_transport_common_clock_series R₀ hR₀ F a hF ha (S x s) (fun j=>P x j s) (Ω s)
      ((exterior_normalized_source_norm (hQ s) (X x s)).trans (hXn x s hs))
      (hPn s x) (fun j=>exterior_tfim_euclidean_heat_gibbs_fixed L b (K s) (g s) (B x j) (t j))
    exact exterior_tfim_common_clock_iterate_bound L b (K s) (g s) (i x) R₀ hR₀ (X x s)
      (hXH x s hs) (hX x s hs) (hXn x s hs) (fun j=>F*Real.exp (-a*(r j:ℝ)))
      (fun _=>by positivity) k (hk s hs) (hLPPL s hs x)
  have htx (x : q) : ContinuousOn (Tx x) (Icc (0:ℝ) 1) := by
    apply continuousOn_tsum (u:=fun j=>C*Real.exp (-μ*(r j:ℝ)))
    · exact exterior_transport_term_continuous_on (S x) (P x) (hSc x) (hPc x)
    · exact (exterior_dyadic_rate_summable hμ R₀ hR₀).mul_left C
    · exact fun j s hs=>(hSeries x s hs).1 j
  have hT : ContinuousOn T (Icc (0:ℝ) 1) := continuousOn_finsetSum _ fun x _=>htx x
  have htxstar (x : q) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (Tx x s)=-Tx x s :=
    exterior_transport_series_skew (S x s) (fun j=>P x j s)
      (exterior_normalized_source_selfadjoint (hQ s) (X x s) (hXH x s hs)) (hPstar s x)
  have hTstar (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (T s)=-T s := by
    unfold T
    rw [show star (∑x,Tx x s)=∑x,star (Tx x s) from map_sum ContinuousLinearMap.adjoint _ _]
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _=>htxstar x s hs)
  refine ⟨htx,htxstar,hT,exterior_skew_flow_tracks_vector T Ω hT hTstar (fun s hs=>?_)⟩
  have hD := exterior_gibbs_vector_path_hasDerivAt Q hQ (∑x,X x s) s (hDer s hs)
  rw [exterior_normalized_source_sum] at hD
  apply hD.hasDerivWithinAt.congr_deriv
  unfold T
  simp only [sum_apply]
  exact Finset.sum_congr rfl (fun x _=>(hSeries x s hs).2.symm)

end TFIMCKG
