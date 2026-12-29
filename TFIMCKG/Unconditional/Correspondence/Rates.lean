module

public import TFIMCKG.Unconditional.Mixing.Main
public import TFIMCKG.NewResults.Providers.K8
public import TFIMCKG.NewResults.Providers.K9
public import TFIMCKG.NewResults.Rods.Characterization

/-!
# Explicit rates on the square

These statements retain the size ranges and clocks of the detailed
bounds. Each mixing bound is on the infimum over all physical times.
The entropy bounds use the original faithful-state formulation.
-/
public section
namespace TFIMCKG.Mixing
open scoped Matrix ComplexOrder

/-- The same subcritical MLSI controls entropy decay for arbitrary states. -/
theorem disorderedClosedEntropy (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g) :
    ∃ a : ℝ, 0 < a ∧ ∀ (L : ℕ) (b : Boundary),
      let hQ := hamiltonian_isHermitian L b K g
      let σ := gibbsDensity _ hQ
      ∀ (ρ : SpinCutMatrix (Site L)), ρ.PosSemidef → ρ.trace = 1 → ∀ t ≥ 0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ ≤
          Real.exp (-a*t) * exteriorEntropyClosed ρ σ := by
  obtain ⟨a,ha,h⟩ := disorderedMLSI K g hK hg hsub
  refine ⟨a,ha,?_⟩
  intro L b hQ σ ρ hρ htr t ht
  exact gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ (pauliProposals L)
    (pauliProposals_isHermitian L) a (h L b) ρ hρ htr ht

/-- Critical polynomial lower bound on the rate-one rod heat-bath gap. -/
theorem rodGap (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_critical_polynomial_gap_from_BG_and_DSS_proof subcriticalSharpness finiteIsingDSS g hg

/-- Critical comparison with the Gaussian KMS gap. -/
theorem rodComparison (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_critical_rod_comparison_from_BG_and_DSS_proof subcriticalSharpness finiteIsingDSS g hg

/-- Critical upper bound on the KMS gap for both boundaries. -/
theorem criticalGap (g : ℝ) (hg : 0 ≤ g) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      tfimGaussianKMSGap L b (tfimThermalCriticalCoupling g) g ≤
        A * Real.log ((L:ℝ)+2)^2 / (L:ℝ)^2 := by
  obtain ⟨A,hA,h⟩ := tfim_critical_three_rates_logTwo_at_fixed_field hg
  exact ⟨A,hA,fun L b hL => (h L b hL).1⟩

/-- The ordered gap estimate has one pair of constants and one size cutoff. -/
theorem orderedGap (K g : ℝ) (hg : 0 < g) (hK : tfimThermalCriticalCoupling g < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∀ b : Boundary,
      tfimGaussianKMSGap L b K g ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨⟨P,p,hP,hp,N,H⟩,⟨F,f,hF,hf,M,G⟩⟩ := tfim_ordered_slowdown K g hg hK
  refine ⟨max P F, min p f, hP.trans_le (le_max_left _ _), lt_min hp hf, max N M, ?_⟩
  intro L hL b
  have h (x y : ℝ) (hx : 0 < x) (hx' : x ≤ max P F) (hy : min p f ≤ y) :
      x * Real.exp (-(y * L)) ≤ max P F * Real.exp (-(min p f * L)) :=
    mul_le_mul hx' (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy
      (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hx.le.trans hx')
  cases b with
  | free => exact (G L ((le_max_right _ _).trans hL)).1.trans (h F f hF (le_max_right _ _) (min_le_right _ _))
  | periodic => exact (H L ((le_max_left _ _).trans hL)).1.trans (h P p hP (le_max_left _ _) (min_le_left _ _))

/-- Polynomial gap, MLSI and the displayed critical mixing time with
the same c and C, including the endpoint ε = 1/2. -/
theorem criticalRates (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        c * Real.rpow ((L : ℝ) + 2) (-C - 2) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        mixingTime L b K g ε ≤ c⁻¹ * Real.rpow ((L : ℝ) + 2) C *
          ((L : ℝ)^2 / 2 * (Real.log 2 + 4*K + 2*g) + Real.log (1 / (2*ε))) := by
  intro K
  obtain ⟨c,C,hc,hC,h⟩ := tfim_critical_polynomial_rates_proof g hg
  refine ⟨c,C,hc,hC,?_⟩
  intro L b hL
  obtain ⟨hp,hs,hm⟩ := h L b hL
  refine ⟨hp,hs,?_⟩
  intro ε hε he
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ Real.log (1 / (2*ε)) :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < 2*ε)).mpr (by linarith))
  have hu : 0 ≤ Real.log 2 + 4*K + 2*g :=
    add_nonneg (add_nonneg ha (mul_nonneg (by norm_num) hK.le)) (by positivity)
  exact upper (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc.le)
    (Real.rpow_nonneg (by positivity) _))
    (add_nonneg (mul_nonneg (by positivity) hu) hb)) (hm ε hε he _ le_rfl)

/-- Exponential bounds on the gap, MLSI and mixing time at every coupling. -/
theorem exponentialRates (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        Real.exp (-C * ((L : ℝ) + 1)) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime L b K g ε ≤ Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log (1/ε)) := by
  obtain ⟨C,hC,h⟩ := tfim_exponential_rates_proof K g hK hg
  refine ⟨C,hC,?_⟩
  intro L b hL
  obtain ⟨hp,hs,hm⟩ := h L b hL
  refine ⟨hp,hs,?_⟩
  intro ε hε he
  have hb : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).mpr he.le)
  exact upper (by positivity) (hm ε hε he _ (by rw [one_div]))

end TFIMCKG.Mixing
