module
public import TFIMCKG.ExteriorTransportSuffixNorm

/-! Norm summability and exact vector endpoint of the physical dyadic
purification transport (the norm-series part of Proposition 5.5). -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Topology

theorem exterior_transport_telescope_hilbert {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] 
    (S : V →L[ℂ] V) (P : ℕ→(V→L[ℂ]V)) (Ω : V)
    (hP : ∀ j,P j Ω=Ω)
    (hA : Tendsto (purificationTransportIterate S P) atTop (𝓝 0))
    (hT : Summable (purificationTransportTerm S P)) :
    (∑' j,purificationTransportTerm S P j) Ω=S Ω := by
  have he (j : ℕ) :
      purificationTransportTerm S P j Ω =
        purificationTransportIterate S P j Ω-purificationTransportIterate S P (j+1) Ω := by
    change purificationTransportIterate S P j (P j Ω) -
      P j (purificationTransportIterate S P j Ω) =
      purificationTransportIterate S P j Ω -
      P j (purificationTransportIterate S P j (P j Ω))
    rw [hP j]
  have hsum (N : ℕ) : (∑ j∈Finset.range N,purificationTransportTerm S P j) Ω =
      S Ω-purificationTransportIterate S P N Ω := by
    induction N with
    | zero => simp [purificationTransportIterate]
    | succ N ih =>
      rw [Finset.sum_range_succ,ContinuousLinearMap.add_apply,ih,he]
      abel
  let f := ContinuousLinearMap.apply ℂ V Ω
  have hr := (f.continuous.continuousAt (x:=(0:V→L[ℂ]V))).tendsto.comp hA
  have hl := (f.continuous.continuousAt (x:=(∑'j,purificationTransportTerm S P j))).tendsto.comp
    hT.hasSum.tendsto_sum_nat
  have hv : Tendsto (fun N => (∑ j∈Finset.range N,purificationTransportTerm S P j) Ω) atTop
      (𝓝 (S Ω)) := by
    have h := tendsto_const_nhds (x:=S Ω) |>.sub hr
    simp only [show f (0:V→L[ℂ]V)=0 by simp [f],sub_zero] at h
    exact h.congr (fun N=> (hsum N).symm)
  exact tendsto_nhds_unique hl hv

theorem exterior_transport_series_skew {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (S : V→L[ℂ]V) (P : ℕ→(V→L[ℂ]V))
    (hS : star S=S) (hP : ∀j,star (P j)=P j) :
    star (∑' j,purificationTransportTerm S P j) = -(∑' j,purificationTransportTerm S P j) := by
  rw [tsum_star,←tsum_neg]
  congr 1
  funext j
  exact purificationTransportTerm_star S P hS hP j

def exteriorDyadicRadius (R₀ : ℕ) (j : ℕ) : ℕ := 2^j*R₀

theorem exterior_dyadic_radius_ge (R₀ : ℕ) (h : 0<R₀) (j : ℕ) :
    j≤exteriorDyadicRadius R₀ j := by
  unfold exteriorDyadicRadius
  exact (Nat.lt_pow_self (by norm_num : 1<2)).le.trans (Nat.le_mul_of_pos_right _ h)

theorem exterior_dyadic_radius_double (R₀ : ℕ) {k j : ℕ} (h : k<j) :
    2*exteriorDyadicRadius R₀ k≤exteriorDyadicRadius R₀ j := by
  unfold exteriorDyadicRadius
  have hp : (2:ℕ)^(k+1)≤2^j := Nat.pow_le_pow_right (by norm_num) h
  simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right R₀ hp

set_option maxHeartbeats 1800000 in
theorem exterior_tfim_dyadic_source_series (L : ℕ) (b : Boundary) (K g : ℝ)
    (i : Site L) (R₀ : ℕ) (hR₀ : 0<R₀)
    (X : SpinCutMatrix (Site L)) (hXH : X.IsHermitian)
    (hX : X ∈ spinCutAlgebra (spinLightConeBall b i R₀ : Set _)) (hXn : ‖X‖≤1)
    (f : ℕ→ℝ) (hf : ∀ j,0≤f j) (hfSum : Summable f) :
    let r := exteriorDyadicRadius R₀
    let B j := spinLightConeBall b i (r j)
    let hQ := hamiltonian_isHermitian L b K g
    let Q := hamiltonian L b K g
    let e j := exteriorRegisterReindex (spinRegisterSplit (B j))
    let hQ' j := physicalEmbedding_hermitian (e j).toStarAlgHom hQ
    let t j := Real.exp (exteriorThermalHeatRate K g*(1+(r j:ℝ))^4)
    let S := exteriorNormalizedGibbsSource hQ X
    let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
    (∀ j, exteriorTiltTestEnvelope ((e j) Q) (hQ' j) ((e j) X) (f j)) →
    Summable (fun j=>‖purificationTransportIterate S P j‖) ∧
    Summable (purificationTransportTerm S P) ∧ Summable (purificationTransportResidual S P) ∧
    (∑' j,purificationTransportTerm S P j) Ω=S Ω ∧
    (∑' j,purificationTransportTerm S P j)+(∑' j,purificationTransportResidual S P j)=S := by
  intro r B hQ Q e hQ' t S P Ω hTilt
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
  have hTherm : 4≤exteriorThermalHeatRate K g := by
    unfold exteriorThermalHeatRate
    have hT : 0≤max 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g)) := le_max_left ..
    linarith only [mul_nonneg (by norm_num : (0:ℝ)≤50) hT]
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
  have hP₀ (j : ℕ) : P j Ω=Ω := exterior_tfim_euclidean_heat_gibbs_fixed L b K g (B j) (t j)
  let E (j : ℕ) := Real.exp (-(r j:ℝ)/2)
  let A := purificationTransportIterate S P
  have hcomp (j : ℕ) : ‖P j*S*P j‖≤(f j+exteriorThermalSourcePrefactor*E j)/2 := by
    have h := exterior_tfim_thermal_source_compression L b K g i (r j) X hXH (hXB j) hXn
      (f j) (hf j) (hTilt j)
    change ‖(P j).comp (S.comp (P j))‖≤_ at h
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
  have hE (j : ℕ) : E j≤Real.exp (-(j:ℝ)/2) := Real.exp_le_exp.mpr
    (by have h : (j:ℝ)≤(r j:ℝ) := by exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j
        linarith only [h])
  have hSumE₀ : Summable (fun j : ℕ => Real.exp (-(j:ℝ)/2)) := by
    have h := Real.summable_exp_nat_mul_iff.mpr (show (-1/2:ℝ)<0 by norm_num)
    convert h using 1
    funext j
    congr 1
    ring
  have hSumE : Summable E := hSumE₀.of_nonneg_of_le (fun _=>by unfold E;positivity) hE
  have hSumEJ₀ : Summable (fun j : ℕ => (j:ℝ)*Real.exp (-(j:ℝ)/2)) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=1/2) (by norm_num)
    convert h using 1
    funext j
    rw [pow_one]
    congr 2
    ring
  have hSumEJ : Summable (fun j : ℕ => (j:ℝ)*E j) :=
    hSumEJ₀.of_nonneg_of_le (fun _=>by unfold E;positivity)
      (fun j=>mul_le_mul_of_nonneg_left (hE j) (Nat.cast_nonneg _))
  have hTotal := ((hfSum.add (hSumE.mul_left exteriorThermalSourcePrefactor)).mul_right (1/2:ℝ)).add
    (hSumEJ.mul_left (2*‖S‖))
  have hA : Summable (fun j=>‖A j‖) := by
    apply (summable_nat_add_iff 1).mp
    apply hTotal.of_nonneg_of_le (fun j=>norm_nonneg _)
    intro j
    simpa only [div_eq_mul_inv,one_div,one_mul] using hIter j
  have hSums := purificationTransport_summable_of_iterate S P hP₁ hA
  have hAlimit : Tendsto A atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hA.tendsto_atTop_zero
  exact ⟨hA,hSums.1,hSums.2,exterior_transport_telescope_hilbert S P Ω hP₀ hAlimit hSums.1,
    purificationTransport_residue_from_summability S P hP₁ hA⟩

end TFIMCKG
