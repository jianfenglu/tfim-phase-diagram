module

public import TFIMCKG.Unconditional.Correspondence.Rates
public import TFIMCKG.GaussianOrdinaryRate

/-!
# The optimal ordinary MLSI rate and the two-dimensional phase diagram

The manuscript optimizes over nonnegative rates, using every faithful
input for entropy production. The same constants used for the gap and
mixing estimates also bound this optimum.
-/

public section
namespace TFIMCKG.Mixing

/-- On every positive square the ordinary rate is the maximum over exactly
the nonnegative admissible rates of the manuscript. -/
theorem optimalMLSI (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ ∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
          gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ}
      (tfimGaussianOrdinaryMLSI L b K g) := by
  obtain ⟨⟨hm,hl⟩,hn⟩ := tfimGaussianOrdinaryMLSI_characterization L b K g hL
  exact ⟨⟨hn,hm⟩,fun _ ha => hl ha.2⟩

/-- The optimal rate is at most twice the gap in this normalization. -/
theorem optimalMLSI_le (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    tfimGaussianOrdinaryMLSI L b K g ≤ 2 * tfimGaussianKMSGap L b K g :=
  tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g _ hL (optimalMLSI L b K g hL).1.2

/-- The uniform disordered lower bounds on both optimal constants. -/
theorem disorderedOptimal (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g) :
    ∃ a : ℝ, 0 < a ∧ ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
      a ≤ tfimGaussianOrdinaryMLSI L b K g ∧ a / 2 ≤ tfimGaussianKMSGap L b K g := by
  obtain ⟨a,ha,h⟩ := disorderedMLSI K g hK hg hsub
  refine ⟨a,ha,?_⟩
  intro L b hL
  have h₁ := (optimalMLSI L b K g hL).2 (show a ∈ _ from ⟨ha.le, h L b⟩)
  exact ⟨h₁, by linarith only [h₁, optimalMLSI_le L b K g hL]⟩

/-- Critical polynomial rates with the explicit time bound, using the
optimal ordinary MLSI constant and the same c,C for the entire statement. -/
theorem criticalOptimal (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤ tfimGaussianKMSGap L b K g ∧
      c * Real.rpow ((L : ℝ) + 2) (-C - 2) ≤ tfimGaussianOrdinaryMLSI L b K g ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        mixingTime L b K g ε ≤ c⁻¹ * Real.rpow ((L : ℝ) + 2) C *
          ((L : ℝ)^2 / 2 * (Real.log 2 + 4*K + 2*g) + Real.log (1 / (2*ε))) := by
  intro K
  obtain ⟨c,C,hc,hC,h⟩ := criticalRates g hg
  refine ⟨c,C,hc,hC,?_⟩
  intro L b hadm
  obtain ⟨hgap,hα,ht⟩ := h L b hadm
  have hL : 0 < L := by rcases hadm with h|h <;> omega
  exact ⟨hgap, (tfimGaussianOrdinaryMLSI_characterization L b K g hL).1.2 hα, ht⟩

/-- At every coupling the same constant controls the two optimal rates
and the worst-case mixing bound for all accuracies in (0,1). -/
theorem exponentialOptimal (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianOrdinaryMLSI L b K g ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime L b K g ε ≤ Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log (1/ε)) := by
  obtain ⟨C,hC,h⟩ := exponentialRates K g hK hg
  refine ⟨C,hC,?_⟩
  intro L b hadm
  obtain ⟨hgap,hα,ht⟩ := h L b hadm
  have hL : 0 < L := by rcases hadm with h|h <;> omega
  exact ⟨hgap, (tfimGaussianOrdinaryMLSI_characterization L b K g hL).1.2 hα, ht⟩

/-- Critical upper rates, including zero transverse field. -/
theorem criticalOptimalUpper (g : ℝ) (hg : 0 ≤ g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      tfimGaussianKMSGap L b K g ≤ A * Real.log ((L : ℝ) + 2)^2 / (L : ℝ)^2 ∧
      tfimGaussianOrdinaryMLSI L b K g ≤ 2 * A * Real.log ((L : ℝ) + 2)^2 / (L : ℝ)^2 := by
  intro K
  obtain ⟨A,hA,h⟩ := criticalGap g hg
  refine ⟨A,hA,?_⟩
  intro L b hL
  refine ⟨h L b hL, (optimalMLSI_le L b K g (by omega)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h L b hL) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Ordered upper rates with the same size cutoff for both boundary types. -/
theorem orderedOptimalUpper (K g : ℝ) (hg : 0 < g) (hK : tfimThermalCriticalCoupling g < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ L ≥ N, ∀ b : Boundary,
      tfimGaussianKMSGap L b K g ≤ C * Real.exp (-(c * L)) ∧
      tfimGaussianOrdinaryMLSI L b K g ≤ 2 * C * Real.exp (-(c * L)) := by
  obtain ⟨C,c,hC,hc,N,h⟩ := orderedGap K g hg hK
  refine ⟨C,c,hC,hc,max 1 N,?_⟩
  intro L hL b
  have hb := h L ((le_max_right _ _).trans hL) b
  refine ⟨hb, (optimalMLSI_le L b K g (by omega)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- The same c,C work in the two critical lower bounds. The constant A
in the upper bounds is independent of L and the boundary as well. -/
theorem criticalOptimalBoth (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      tfimGaussianKMSGap L b K g ∈ Set.Icc (c * Real.rpow ((L : ℝ) + 2) (-C))
        (A * Real.log ((L : ℝ) + 2)^2 / (L : ℝ)^2) ∧
      tfimGaussianOrdinaryMLSI L b K g ∈ Set.Icc (c * Real.rpow ((L : ℝ) + 2) (-C - 2))
        (2 * A * Real.log ((L : ℝ) + 2)^2 / (L : ℝ)^2) := by
  intro K
  obtain ⟨c,C,hc,hC,hl⟩ := criticalOptimal g hg
  obtain ⟨A,hA,hu⟩ := criticalOptimalUpper g hg.le
  refine ⟨c,C,A,hc,hC,hA,?_⟩
  intro L b hL
  obtain ⟨hgap,hα,_⟩ := hl L b (by cases b <;> simp <;> omega)
  obtain ⟨hgap',hα'⟩ := hu L b hL
  exact ⟨⟨hgap,hgap'⟩,⟨hα,hα'⟩⟩

/-- In the ordered phase both rates are exponentially small and the mixing
time is exponentially large, simultaneously for both boundaries. -/
theorem orderedOptimalBoth (K g : ℝ) (hg : 0 < g) (hK : tfimThermalCriticalCoupling g < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ (L : ℕ) (b : Boundary), N ≤ L →
      tfimGaussianKMSGap L b K g ∈ Set.Icc (Real.exp (-(C*L))) (Real.exp (-(c*L))) ∧
      tfimGaussianOrdinaryMLSI L b K g ∈ Set.Icc (Real.exp (-(C*L))) (Real.exp (-(c*L))) ∧
      mixingTime L b K g (1/4) ∈ Set.Icc (Real.exp (c*L)) (Real.exp (C*L)) := by
  have h0 := ((tfim_thermalCriticalCoupling_pos hg.le).trans hK).le
  obtain ⟨A,hA,hlo⟩ := exponentialOptimal K g h0 hg
  obtain ⟨D,d,hD,hd,M,hhi⟩ := orderedOptimalUpper K g hg hK
  obtain ⟨u,hu,M',ht⟩ := orderedSlowdown K g hg hK
  obtain ⟨v,hv,ht'⟩ := exponentialUpper K g h0 hg
  obtain ⟨R,hR⟩ := exists_nat_gt (Real.log (2*D) / (d/2))
  let c := min u (d/2)
  let C := max v (2*A)
  refine ⟨c,C,lt_min hu (by positivity),hv.trans_le (le_max_left _ _),
    max (max M M') (max 3 R),?_⟩
  intro L b hL
  have hL₃ : 3 ≤ L := by omega
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨hl,ha,_⟩ := hlo L b (by cases b <;> simp <;> omega)
  obtain ⟨hl',ha'⟩ := hhi L (by omega) b
  have hlow : Real.exp (-(C * L)) ≤ Real.exp (-A * ((L:ℝ)+1)) := by
    rw [Real.exp_le_exp, neg_mul]
    apply neg_le_neg
    exact (show A*((L:ℝ)+1) ≤ 2*A*L by nlinarith only [hA,hL₁]).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hupp : 2*D * Real.exp (-(d*L)) ≤ Real.exp (-(c*L)) := by
    have hlog := (div_lt_iff₀ (by positivity : 0 < d/2)).mp hR
    have hR' : (R:ℝ) ≤ L := by exact_mod_cast (show R ≤ L by omega)
    have hlog' := hlog.le.trans (mul_le_mul_of_nonneg_right hR' (by positivity))
    have hc := mul_le_mul_of_nonneg_right (show c ≤ d/2 from min_le_right _ _) (Nat.cast_nonneg L)
    calc
      _ = Real.exp (Real.log (2*D) - d*L) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hc,hlog'])
  have hupp' : D * Real.exp (-(d*L)) ≤ Real.exp (-(c*L)) :=
    (mul_le_mul_of_nonneg_right (by linarith : D ≤ 2*D) (Real.exp_pos _).le).trans hupp
  exact ⟨⟨hlow.trans hl,hl'.trans hupp'⟩,⟨hlow.trans ha,ha'.trans hupp⟩,
    ⟨(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg L))).trans (ht L b (by omega)),
      (ht' L b hL₃).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg L)))⟩⟩

end TFIMCKG.Mixing
