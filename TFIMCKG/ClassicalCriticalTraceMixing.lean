module
public import TFIMCKG.GaussianWorstCaseTraceMixing
public import TFIMCKG.ClassicalCriticalIntercept
public import TFIMCKG.SpinCutNorms
/-! A fixed-accuracy upper mixing time for the actual physical CKG semigroup,
including pure inputs.  For the classical critical intercept the only input
not proved here is the critical heat-bath gap lower bound of Lubetzky--Sly
(Theorem 4.2), for either boundary and independent rate-one site clocks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator

theorem tfim_hamiltonian_volume_norm (L : ℕ) (b : Boundary) (K g : ℝ) :
    ‖hamiltonian L b K g‖ ≤ (4*|K|+|g|)*(L:ℝ)^2 := by
  rw [hamiltonian_eq_spinCut_sum]
  have h := norm_add_le (∑ e∈bonds L b,cutBondTerm K e) (∑ x : Site L,cutFieldTerm g x)
  have h₁:=norm_sum_le (bonds L b) (cutBondTerm K)
  have h₂:=norm_sum_le (Finset.univ : Finset (Site L)) (cutFieldTerm g)
  simp [norm_cutBondTerm_spectral] at h₁
  simp [norm_cutFieldTerm_spectral] at h₂
  have hc : ((bonds L b).card:ℝ)≤4*(L:ℝ)^2 := by exact_mod_cast classical_card_bonds_le L b
  have hc' := mul_le_mul_of_nonneg_right hc (abs_nonneg K)
  linarith

theorem tfim_uniform_input_entropy_cost (L : ℕ) (b : Boundary) (K g : ℝ)
    (η : FaithfulDensityMatrix (ClassicalConfiguration L)) :
    umegakiEntropy η (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
      (Real.log 2+8*|K|+2*|g|)*(L:ℝ)^2 := by
  have h:=umegakiEntropy_gibbsDensity_le_log_card_add_two_norm η _ (hamiltonian_isHermitian L b K g)
  have hc : Fintype.card (ClassicalConfiguration L)=2^(L^2) := by
    rw [show Fintype.card (ClassicalConfiguration L)=Fintype.card (Site L → Bool) from rfl,Fintype.card_fun,card_site]
    simp
  rw [hc,Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  linarith only [h,tfim_hamiltonian_volume_norm L b K g]

/-- Simultaneous trace-norm mixing estimate, with the explicit input entropy
budget and for all transverse fields. No full-rank assumption on the input. -/
theorem tfim_half_trace_time_of_MLSI (L : ℕ) (b : Boundary) (K g α ε t : ℝ)
    (hα : 0<α) (hε : 0<ε) (ht : 0≤t)
    (hM : ∀η : FaithfulDensityMatrix (ClassicalConfiguration L),
      α*umegakiEntropy η (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
       gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) η)
    (hclock : (Real.log (1+(Real.log 2+8*|K|+2*|g|)*(L:ℝ)^2)+2*Real.log (1/ε))/α≤t)
    {ρ : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
      (pauliProposals L) t ρ-gibbsState _ (hamiltonian_isHermitian L b K g))/2≤ε := by
  have h0 : 0≤Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  exact gaussian_half_trace_le_of_MLSI (hamiltonian_isHermitian L b K g) (pauliProposals L)
    (pauliProposals_isHermitian L) α _ ε t hα (by positivity) hε ht hM
    (tfim_uniform_input_entropy_cost L b K g) hclock hρ htr

/-- Sharp output of this argument: the classical Poincaré lower bound of
order L^{-d} yields a simultaneous O(L^{d+2}(log(2+L)+log(1/ε))) quantum
trace mixing time in either boundary. The source also contains its explicit
polynomial envelope at fixed accuracy below. -/
theorem tfim_zero_field_logarithmic_trace_clock_of_heatBathGap_lower
    (K a : ℝ) (d N : ℕ) (ha : 0<a)
    (hLS : ∀ (L : ℕ) (b : Boundary), N≤L → 0<L → a/(L:ℝ)^d≤classicalHeatBathGap L b K) :
    ∃ C>(0:ℝ),∀ (L : ℕ) (b : Boundary),N≤L→0<L→∀ (ε t : ℝ),0<ε→0≤t→
      (Real.log (1+(Real.log 2+8*|K|)*(L:ℝ)^2)+2*Real.log (1/ε))/(C/(L:ℝ)^(d+2))≤t →
      ∀ (ρ : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ),
      ρ.PosSemidef→ρ.trace=1→ matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K 0) (pauliProposals L) t ρ-
          gibbsState _ (hamiltonian_isHermitian L b K 0))/2≤ε := by
  obtain ⟨C,hC,h⟩:=tfim_zero_field_polynomial_MLSI_of_heatBathGap_lower K a d N ha hLS
  refine ⟨C,hC,?_⟩
  intro L b hN hL ε t hε ht hclock ρ hρ htr
  apply tfim_half_trace_time_of_MLSI L b K 0 _ ε t (by positivity) hε ht (h L b hN hL) _ hρ htr
  simpa using hclock

/-- In particular both possible boundary conditions have a polynomial
worst-case mixing time at fixed accuracy. -/
theorem tfim_zero_field_polynomial_trace_mixing_of_heatBathGap_lower
    (K a ε : ℝ) (d N : ℕ) (ha : 0<a) (hε : 0<ε) (hε1 : ε≤1)
    (hLS : ∀ (L : ℕ) (b : Boundary), N≤L → 0<L → a/(L:ℝ)^d≤classicalHeatBathGap L b K) :
    ∃ T>(0:ℝ),∀ (L : ℕ) (b : Boundary),N≤L→0<L→∀ (t : ℝ),T*(L:ℝ)^(d+4)≤t →
      ∀ (ρ : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ),
      ρ.PosSemidef→ρ.trace=1→ matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K 0) (pauliProposals L) t ρ-
          gibbsState _ (hamiltonian_isHermitian L b K 0))/2≤ε := by
  obtain ⟨C,hC,h⟩:=tfim_zero_field_logarithmic_trace_clock_of_heatBathGap_lower K a d N ha hLS
  let s:=Real.log 2+8*|K|
  have hs : 0≤s := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have he : 0≤Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  let T:=(1+s+2*Real.log (1/ε))/C
  have hT : 0<T := by dsimp [T]; positivity
  refine ⟨T,hT,?_⟩
  intro L b hN hL t ht
  have hL' : 1≤(L:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hL)
  have hL2 : 1≤(L:ℝ)^2 := by nlinarith [sq_nonneg ((L:ℝ)-1)]
  have heL:=mul_nonneg he (sub_nonneg.mpr hL2)
  have hlog:=Real.log_le_sub_one_of_pos (show 0<1+s*(L:ℝ)^2 by positivity)
  have hb : Real.log (1+s*(L:ℝ)^2)+2*Real.log (1/ε)≤(1+s+2*Real.log (1/ε))*(L:ℝ)^2 := by
    nlinarith only [heL,hlog,hL2]
  have hclock : (Real.log (1+s*(L:ℝ)^2)+2*Real.log (1/ε))/(C/(L:ℝ)^(d+2))≤t := by
    calc
      _ ≤ (1+s+2*Real.log (1/ε))*(L:ℝ)^2/(C/(L:ℝ)^(d+2)) := (div_le_div_iff_of_pos_right (by positivity)).mpr hb
      _ = T*(L:ℝ)^(d+4) := by
        dsimp [T]; rw [show d+4=d+2+2 by omega,pow_add (L:ℝ) (d+2) 2,div_div_eq_mul_div]
        ring
      _ ≤ t := ht
  exact h L b hN hL ε t hε ((by positivity : 0≤T*(L:ℝ)^(d+4)).trans ht) hclock

end TFIMCKG

