module

public import TFIMCKG.Unconditional.Mixing.Time
public import TFIMCKG.Unconditional.Mixing.Initial
public import TFIMCKG.Unconditional.Sharpness.Free
public import TFIMCKG.Unconditional.DSS.SingleSite
public import TFIMCKG.Unconditional.Gross.Main
public import TFIMCKG.Unconditional.CDL.SinglePair
public import TFIMCKG.ExteriorDisorderedEntropyFromStandardDSS

/-! Uniform modified log-Sobolev inequality and logarithmic mixing. -/
@[expose] public noncomputable section
namespace TFIMCKG.Mixing
open scoped Matrix ComplexOrder

/-- No imported comparison, susceptibility or entropy hypothesis is needed. -/
theorem disorderedMLSI (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g) :
    ∃ a : ℝ, 0 < a ∧ ∀ (L : ℕ) (b : Boundary),
      ∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
      a * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ := by
  obtain ⟨c,hc,hCDL⟩ := entropyFlowCDLSinglePairBound_exists
  obtain ⟨Cp,hCp,hProd⟩ := qubitProductGross
  exact exterior_original_disordered_MLSI_from_BG_Poisson_and_standard_DSS K g c Cp
    hK hg hsub hc hCp subcriticalSharpness finiteIsingDSS hCDL hProd

private theorem logBudget {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    {L : ℕ} (hL : 1 ≤ L) (ε : ℝ)
    (hp : a ≤ Real.log L + Real.log (1/ε)) :
    Real.log (1+B*(L:ℝ)^2) + 2*Real.log (1/ε) ≤
      (Real.log (1+B)/a+2)*(Real.log L+Real.log (1/ε)) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  have hi : 1+B*(L:ℝ)^2 ≤ (1+B)*(L:ℝ)^2 := by nlinarith
  have hj := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hj
  push_cast at hj
  have hk := mul_le_mul_of_nonneg_left hp (div_nonneg hb ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hk
  linarith only [hj,hk]

/-- Theorem 1.1(i) on the square. The same constant works at every
positive size and accuracy, including one site as ε approaches one. -/
theorem rapidMixing (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime L b K g ε ≤ C * (Real.log L + Real.log (1/ε)) := by
  obtain ⟨r,hr,hM⟩ := disorderedMLSI K g hK hg hsub
  obtain ⟨u,hu,hu',hinit⟩ := initial_bound K g
  let B := Real.log 2 + 8*|K| + 2*|g|
  let a := min (Real.log 2) (Real.log (1/u))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := lt_min h2 (Real.log_pos ((one_lt_div hu).mpr hu'))
  have hb : 0 ≤ B := by unfold B; positivity
  have hlog : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  let C := (Real.log (1+B)/a+2)/r
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro L b hL ε hε hε'
  have hl : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have he : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).mpr hε'.le)
  have ht : 0 ≤ C*(Real.log L+Real.log (1/ε)) := mul_nonneg hc.le (add_nonneg hl he)
  by_cases h : L = 1 ∧ u ≤ ε
  · obtain ⟨rfl,huε⟩ := h
    exact le_trans (upper le_rfl (fun ρ hρ htr => (hinit b ρ hρ htr).trans huε)) ht
  have hp : a ≤ Real.log L + Real.log (1/ε) := by
    by_cases h₁ : L = 1
    · have hlt := lt_of_not_ge (fun huε => h ⟨h₁,huε⟩)
      exact (min_le_right _ _).trans ((Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le hε hlt.le)).trans (le_add_of_nonneg_left hl))
    · have hL₂ : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
      exact (min_le_left _ _).trans ((Real.log_le_log (by norm_num) hL₂).trans
        (le_add_of_nonneg_right he))
  apply upper ht
  intro ρ hρ htr
  apply tfim_half_trace_time_of_MLSI L b K g r ε _ hr hε ht (hM L b) _ hρ htr
  unfold C
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (logBudget hb ha hL ε hp) hr.le

end TFIMCKG.Mixing
