module

public import TFIMCKG.Unconditional.Mixing.Time
public import TFIMCKG.NewResults.Providers.K3
public import TFIMCKG.Unconditional.Ordered.Slowdown

/-! Convert the two gap estimates to exponential bounds at quarter error. -/
@[expose] public noncomputable section
namespace TFIMCKG.Mixing

/-- Turn the separate prefactors in the ordered slowdown into one common exponent. -/
theorem orderedLowerOfSlowdown (K g : ℝ)
    (h : OrderedGaussianExponentialSlowdown .periodic K g ∧
         OrderedGaussianExponentialSlowdown .free K g) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (L : ℕ) (b : Boundary), N ≤ L →
      ∀ t : ℝ, 0 ≤ t → Mixed L b K g (1/4) t → Real.exp (c*L) ≤ t := by
  have one (b : Boundary) (hb : OrderedGaussianExponentialSlowdown b K g) :
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
        ∀ t : ℝ, 0 ≤ t → Mixed L b K g (1/4) t → Real.exp (c*L) ≤ t := by
    obtain ⟨D,d,hD,hd,N,hN⟩ := hb
    have ha : 0 < Real.log 2 / D := div_pos (Real.log_pos (by norm_num)) hD
    have hd2 : 0 < d/2 := by positivity
    obtain ⟨M,hM⟩ := exists_nat_gt (-Real.log (Real.log 2 / D) / (d/2))
    refine ⟨d/2,hd2,max M N,?_⟩
    intro L hL t ht hm
    have hML : (M:ℝ) ≤ L := by exact_mod_cast (le_max_left M N).trans hL
    have hh := (div_lt_iff₀ hd2).mp (hM.trans_le hML)
    refine le_trans ?_ ((hN L ((le_max_right M N).trans hL)).2.2 t ht hm)
    rw [← Real.exp_log ha, ← Real.exp_add, Real.exp_le_exp]
    linarith
  obtain ⟨a,ha,A,hA⟩ := one .periodic h.1
  obtain ⟨d,hd,D,hD⟩ := one .free h.2
  refine ⟨min a d,lt_min ha hd,max A D,?_⟩
  intro L b hL t ht hm
  cases b with
  | periodic =>
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left a d)
      (Nat.cast_nonneg L))).trans (hA L ((le_max_left A D).trans hL) t ht hm)
  | free =>
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right a d)
      (Nat.cast_nonneg L))).trans (hD L ((le_max_right A D).trans hL) t ht hm)

/-- Absorb the fixed accuracy factor and L+1 into the exponential. -/
theorem expClock (A : ℝ) (hA : 0 < A) (L : ℕ) (hL : 3 ≤ L) :
    Real.exp (A*((L:ℝ)+1)) * (1+Real.log ((1/4:ℝ)⁻¹)) ≤
      Real.exp ((2*A+Real.log 4)*L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu : 1+Real.log ((1/4:ℝ)⁻¹) ≤ Real.exp (Real.log 4) := by
    norm_num
    linarith [Real.add_one_le_exp (Real.log 4)]
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- Theorem 1.1(iii), upper bound, in fact at all K ≥ 0. -/
theorem exponentialUpper (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 3 ≤ L →
      mixingTime L b K g (1/4) ≤ Real.exp (C*L) := by
  obtain ⟨A,hA,H⟩ := tfim_exponential_rates_proof K g hK hg
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2*A+Real.log 4, by positivity, ?_⟩
  intro L b hL
  have ha : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L) := by
    cases b
    · exact .inl ⟨rfl,by omega⟩
    · exact .inr ⟨rfl,hL⟩
  exact upper (Real.exp_pos _).le ((H L b ha).2.2 (1/4) (by norm_num) (by norm_num)
    _ (expClock A hA L hL))

/-- Theorem 1.1(iii), lower bound at every strictly ordered coupling. -/
theorem orderedSlowdown (K g : ℝ) (hg : 0 < g)
    (hOrdered : tfimThermalCriticalCoupling g < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (L : ℕ) (b : Boundary), N ≤ L →
      Real.exp (c*L) ≤ mixingTime L b K g (1/4) := by
  obtain ⟨c,hc,N,H⟩ := orderedLowerOfSlowdown K g (tfim_ordered_slowdown K g hg hOrdered)
  have hK := ((tfim_thermalCriticalCoupling_pos hg.le).trans hOrdered).le
  refine ⟨c,hc,max 1 N,?_⟩
  intro L b hL
  exact lower ((le_max_left 1 N).trans hL) hK hg.le (by norm_num)
    (H L b ((le_max_right 1 N).trans hL))

end TFIMCKG.Mixing
