module
public import TFIMCKG.ExteriorTransportSummability
public import TFIMCKG.ExteriorLongerThermalClock
public import TFIMCKG.ExteriorThermalCutFactors

/-! Exact dyadic transport for a common upper thermal clock. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Topology

theorem exterior_normalized_source_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    ‖exteriorNormalizedGibbsSource hQ X‖≤‖X‖ := by
  have h := exterior_approx_gibbs_source_norm hQ X (((gibbsDensity Q hQ).matrix*X).trace.re)
  exact h.trans (by linarith only [exterior_gibbs_test_abs_le_norm hQ X])

set_option maxHeartbeats 1800000 in
theorem exterior_tfim_common_clock_iterate_bound (L : ℕ) (b : Boundary) (K g : ℝ)
    (i : Site L) (R₀ : ℕ) (hR₀ : 0<R₀)
    (X : SpinCutMatrix (Site L)) (hXH : X.IsHermitian)
    (hX : X ∈ spinCutAlgebra (spinLightConeBall b i R₀ : Set _)) (hXn : ‖X‖≤1)
    (f : ℕ→ℝ) (hf : ∀ j,0≤f j) (k : ℝ) (hk : exteriorThermalHeatRate K g≤k) :
    let r := exteriorDyadicRadius R₀
    let B j := spinLightConeBall b i (r j)
    let hQ := hamiltonian_isHermitian L b K g
    let Q := hamiltonian L b K g
    let e j := exteriorRegisterReindex (spinRegisterSplit (B j))
    let hQ' j := physicalEmbedding_hermitian (e j).toStarAlgHom hQ
    let t j := Real.exp (k*(1+(r j:ℝ))^4)
    let S := exteriorNormalizedGibbsSource hQ X
    let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
    (∀ j, exteriorTiltTestEnvelope ((e j) Q) (hQ' j) ((e j) X) (f j)) →
    ∀ j, ‖purificationTransportIterate S P (j+1)‖≤
      (f j+exteriorThermalSourcePrefactor*Real.exp (-(r j:ℝ)/2))/2+
        2*‖S‖*((j:ℝ)*Real.exp (-(r j:ℝ)/2)) := by
  intro r B hQ Q e hQ' t S P hTilt
  have hRm : Monotone r := by
    intro a b h
    unfold r exteriorDyadicRadius
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
  have hB : Monotone B := fun j k h x hx=>
    (mem_spinLightConeBall_iff_dist b i x (r k)).mpr
      (((mem_spinLightConeBall_iff_dist b i x (r j)).mp hx).trans_le (hRm h))
  have hsub : (spinLightConeBall b i R₀ : Set (Site L))⊆(B 0 : Set (Site L)) := by
    have h : r 0=R₀ := by simp [r,exteriorDyadicRadius]
    unfold B
    rw [h]
  have hXB (j : ℕ) : X∈spinCutAlgebra (B j : Set (Site L)) := by
    apply Algebra.adjoin_mono (s := {A | ∃ x ∈ (spinLightConeBall b i R₀ : Set (Site L)),
      A=pauliX x ∨ A=pauliZ x}) _ hX
    rintro P ⟨x,hx,hP⟩
    exact ⟨x,(Finset.coe_subset.mpr (hB (Nat.zero_le j))) (hsub hx),hP⟩
  have ht (j : ℕ) : 0<t j := Real.exp_pos _
  have hTherm₀ : 4≤exteriorThermalHeatRate K g := by
    unfold exteriorThermalHeatRate
    have hT : 0≤max 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g)) := le_max_left ..
    linarith only [mul_nonneg (by norm_num : (0:ℝ)≤50) hT]
  have hTherm := hTherm₀.trans hk
  have hs (j : ℕ) (a : B j×Fin 3) :
      (exteriorTFIMRegionalProposal L (B j) a).IsHermitian := pauliProposals_isHermitian L _
  have hn (j : ℕ) (a : B j×Fin 3) : ‖exteriorTFIMRegionalProposal L (B j) a‖≤1 :=
    norm_pauliProposals_spectral_le ..
  have hstar (j : ℕ) : star (P j)=P j := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (exteriorDoubledHeatEuclidean_symmetric hQ _ (hs j) (hn j) (t j))
  have hP₁ (j : ℕ) : ‖P j‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ _ (hs j) (hn j) (t j) (ht j).le
  let E (j : ℕ) := Real.exp (-(r j:ℝ)/2)
  let A := purificationTransportIterate S P
  have hcomp (j : ℕ) : ‖P j*S*P j‖≤(f j+exteriorThermalSourcePrefactor*E j)/2 := by
    have h := exterior_tfim_thermal_source_compression L b K g i (r j) X hXH (hXB j) hXn
      (f j) (hf j) (hTilt j)
    let t₀ := Real.exp (exteriorThermalHeatRate K g*(1+(r j:ℝ))^4)
    have htime : t₀≤t j := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hk (by positivity))
    apply (exterior_compression_antitone_in_time hQ _ (hs j) (hn j) S t₀ (t j) htime).trans
    rw [mul_assoc]
    exact h
  have hIter (j : ℕ) : ‖A (j+1)‖≤(f j+exteriorThermalSourcePrefactor*E j)/2+2*‖S‖*((j:ℝ)*E j) := by
    have hSuffix (k : ℕ) (hkj : k<j) :
        ‖(P k-1)*transportFilterSuffix P k (j+1)‖≤E j := by
      apply (exterior_tfim_doubled_heat_suffix_norm L b K g B hB t ht k j hkj).trans
      exact exterior_quartic_clock_ratio (Nat.cast_nonneg (r k))
        (by exact_mod_cast exterior_dyadic_radius_double R₀ hkj) hTherm
    have h := purificationTransport_iterate_bound S P hstar hP₁ j (fun _=>E j) hSuffix
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    exact h.trans (add_le_add (hcomp j) le_rfl)
  exact hIter

end TFIMCKG
