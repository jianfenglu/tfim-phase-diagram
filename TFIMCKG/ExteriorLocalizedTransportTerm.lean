module
public import TFIMCKG.ExteriorThermalCutFactors
public import TFIMCKG.ExteriorTransportSummability

/-! Literal supported approximate transport terms at each finite
dyadic scale and the corresponding quantitative replacement cost. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_doubled_transport_iterate_local {S : Set ι}
    (T : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)
    (P : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (hT : exteriorDoubledLocalCLM S T) (hP : ∀ k,exteriorDoubledLocalCLM S (P k)) (j : ℕ) :
    exteriorDoubledLocalCLM S (purificationTransportIterate T P j) := by
  induction j with
  | zero => exact hT
  | succ j ih =>
    rw [purificationTransportIterate]
    exact exterior_doubled_local_clm_mul (exterior_doubled_local_clm_mul (hP j) ih) (hP j)

theorem exterior_doubled_transport_term_local {S : Set ι}
    (T : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)
    (P : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (hT : exteriorDoubledLocalCLM S T) (hP : ∀ k,exteriorDoubledLocalCLM S (P k)) (j : ℕ) :
    exteriorDoubledLocalCLM S (purificationTransportTerm T P j) := by
  let hA := exterior_doubled_transport_iterate_local T P hT hP j
  exact exterior_doubled_local_clm_sub (exterior_doubled_local_clm_mul hA (hP j))
    (exterior_doubled_local_clm_mul (hP j) hA)

set_option maxHeartbeats 1200000 in
theorem exterior_tfim_thermal_transport_term_cut (K g : ℝ) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (L : ℕ) (b : Boundary) (i : Site L) (R₀ : ℕ)
      (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (spinLightConeBall b i R₀ : Set _))
      (j ℓ : ℕ), exteriorDyadicRadius R₀ j+1<ℓ →
      let r := exteriorDyadicRadius R₀
      let B k := spinLightConeBall b i (r k)
      let D := spinLightConeBall b i ℓ
      let Q := hamiltonian L b K g
      let Qc := spinInteriorHamiltonian (bonds L b) D K g
      let hQ := hamiltonian_isHermitian L b K g
      let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) D K g
      let t k := Real.exp (exteriorThermalHeatRate K g*(1+(r k:ℝ))^4)
      let P k := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B k)) (t k)
      let Pc k := exteriorDoubledHeatEuclidean hQc (exteriorTFIMRegionalProposal L (B (min k j))) (t (min k j))
      let μ := ((gibbsDensity Q hQ).matrix*X).trace.re
      let S := exteriorNormalizedGibbsSource hQ X
      let Sc := exteriorApproxGibbsSource Qc X μ
      let T := purificationTransportTerm S P j
      let Tc := purificationTransportTerm Sc Pc j
      exteriorDoubledLocalCLM (D:Set (Site L)) Tc ∧
      ‖T-Tc‖≤‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖+
        4*‖Sc‖*(j+1:ℕ)*(t j*(B j).card*C*Real.exp (-c*((ℓ:ℝ)-(r j:ℝ)-1))) := by
  obtain ⟨C,c,hC,hc,hCut⟩ := exterior_tfim_ball_heat_cut_error K g
  refine ⟨C,c,hC,hc,?_⟩
  intro L b i R₀ X hX j ℓ hℓ r B D Q Qc hQ hQc t P Pc μ S Sc T Tc
  change r j+1<ℓ at hℓ
  have hRt (k : ℕ) : R₀≤r k := by
    unfold r exteriorDyadicRadius
    have h : 1≤(2:ℕ)^k := Nat.one_le_two_pow
    simpa only [one_mul] using Nat.mul_le_mul_right R₀ h
  have hRm : Monotone r := fun u v huv=> Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) huv)
  have hBm : Monotone B := fun u v huv x hx=>
    (mem_spinLightConeBall_iff_dist b i x (r v)).mpr
      (((mem_spinLightConeBall_iff_dist b i x (r u)).mp hx).trans_le (hRm huv))
  have hBD : B j⊆D := fun x hx=>
    (mem_spinLightConeBall_iff_dist b i x ℓ).mpr
      (((mem_spinLightConeBall_iff_dist b i x (r j)).mp hx).trans_le (by omega))
  have hSD : X∈spinCutAlgebra (D:Set (Site L)) := by
    have he : (spinLightConeBall b i R₀ : Set (Site L))⊆(D:Set (Site L)) := by
      intro x hx
      exact hBD ((mem_spinLightConeBall_iff_dist b i x (r j)).mpr
        (((mem_spinLightConeBall_iff_dist b i x R₀).mp hx).trans_le (hRt j)))
    exact Algebra.adjoin_mono (by
      rintro _ ⟨x,hx,h⟩
      exact ⟨x,he hx,h⟩) hX
  have hSc : exteriorDoubledLocalCLM (D:Set (Site L)) Sc :=
    exterior_gibbs_source_cut_local _ Qc X (spinInterior_mem _ _ _ _) hSD μ
  have hPc (k : ℕ) : exteriorDoubledLocalCLM (D:Set (Site L)) (Pc k) :=
    exterior_tfim_common_cut_heat_local L b K g (B (min k j)) D
      ((hBm (min_le_right k j)).trans hBD) (t (min k j))
  refine ⟨exterior_doubled_transport_term_local Sc Pc hSc hPc j,?_⟩
  have hp (k : ℕ) (a : B k×Fin 3) :
      (exteriorTFIMRegionalProposal L (B k) a).IsHermitian := pauliProposals_isHermitian L _
  have hn (k : ℕ) (a : B k×Fin 3) : ‖exteriorTFIMRegionalProposal L (B k) a‖≤1 :=
    norm_pauliProposals_spectral_le ..
  have ht (k : ℕ) : 0<t k := Real.exp_pos _
  have hP1 (k : ℕ) : ‖P k‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ _ (hp k) (hn k) (t k) (ht k).le
  have hPc1 (k : ℕ) : ‖Pc k‖≤1 := by
    unfold Pc
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQc _ (hp _) (hn _) _ (ht _).le
  have hsource : ‖S-Sc‖≤‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖/2 :=
    exterior_gibbs_source_cut_norm Q Qc X μ
  let d := t j*(B j).card*C*Real.exp (-c*((ℓ:ℝ)-(r j:ℝ)-1))
  have hdK (k : ℕ) (hk : k∈Finset.range (j+1)) : ‖P k-Pc k‖≤d := by
    have hk' : k≤j := by have := Finset.mem_range.mp hk;omega
    have hr := hRm hk'
    have hrℓ : r k+1<ℓ := by omega
    have he := hCut L b i (r k) ℓ hrℓ (t k) (ht k).le
    unfold Pc
    rw [min_eq_left hk']
    apply he.trans
    have ht' : t k≤t j := by
      unfold t
      have hc0 : 0≤exteriorThermalHeatRate K g := by unfold exteriorThermalHeatRate;positivity
      gcongr
    have hB' : ((B k).card:ℝ)≤(B j).card := by exact_mod_cast Finset.card_le_card (hBm hk')
    have hr' : (r k:ℝ)≤(r j:ℝ) := by exact_mod_cast hr
    have hExp : Real.exp (-c*((ℓ:ℝ)-(r k:ℝ)-1))≤Real.exp (-c*((ℓ:ℝ)-(r j:ℝ)-1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hr')]
    unfold d
    apply mul_le_mul _ hExp (Real.exp_pos _).le (by positivity)
    apply mul_le_mul_of_nonneg_right _ hC
    exact mul_le_mul ht' hB' (Nat.cast_nonneg _) (ht _).le
  have hsum : ∑ k∈Finset.range (j+1),‖P k-Pc k‖≤((j+1:ℕ):ℝ)*d := by
    apply (Finset.sum_le_sum (fun k hk=>hdK k hk)).trans_eq
    simp [nsmul_eq_mul]
  have hh := exterior_transport_commutator_cut_error S Sc P Pc hP1 hPc1 j
  calc
    _ ≤ _ := hh
    _ ≤ 2*(‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖/2)+4*‖Sc‖*(((j+1:ℕ):ℝ)*d) := by
      gcongr
    _ = _ := by unfold d;ring

end TFIMCKG
