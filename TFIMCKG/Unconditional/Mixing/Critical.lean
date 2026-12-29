module

public import TFIMCKG.Unconditional.Mixing.Time
public import TFIMCKG.NewResults.Providers.K4

/-! Both directions at the critical coupling. The lower bound includes
the classical field g = 0. The upper bound covers every positive side
length and all accuracies strictly between zero and one. -/
@[expose] public noncomputable section
namespace TFIMCKG.Mixing
open scoped Matrix ComplexOrder

/-- Convert the sharp critical slowdown to the exact log L used in the introduction. -/
theorem criticalLower {g : ℝ} (hg : 0 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      ∀ t : ℝ, 0 ≤ t → Mixed L b (tfimThermalCriticalCoupling g) g (1/4) t →
        c * (L:ℝ)^2 / (Real.log L)^2 ≤ t := by
  obtain ⟨A, hA, h⟩ := tfim_critical_three_rates_logTwo_at_fixed_field hg
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (4*A), by positivity, ?_⟩
  intro L b hL t ht hm
  have h8 : (8:ℝ) ≤ L := by exact_mod_cast hL
  have hl : (1:ℝ) < L := by linarith
  have lp : 0 < Real.log L := Real.log_pos hl
  have lq : 0 < Real.log ((L:ℝ)+2) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by positivity) (show (L:ℝ)+2 ≤ (L:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hsq : Real.log ((L:ℝ)+2)^2 ≤ 4 * (Real.log L)^2 := by nlinarith
  have hl' : (0:ℝ) < L := by linarith
  calc
    _ = Real.log 2 / (A * (4 * (Real.log L)^2) / (L:ℝ)^2) := by
      field_simp
    _ ≤ Real.log 2 / (A * Real.log ((L:ℝ)+2)^2 / (L:ℝ)^2) :=
      div_le_div_of_nonneg_left h2.le (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hA.le) (sq_nonneg _))
    _ ≤ t := (h L b hL).2.2 t ht hm

/-- With unordered simple bonds, L=1,2 periodic squares have the free bond set. -/
theorem smallBonds (L : ℕ) (h : 1 ≤ L) (h' : L < 3) :
    bonds L .periodic = bonds L .free := by
  have hc (i j : Fin L) (hij : i ≠ j) :
      coordinateNeighbor .periodic i j = coordinateNeighbor .free i j := by
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rcases (show i.val+1 = j.val ∨ j.val+1 = i.val by omega) with e | e
    · simp only [coordinateNeighbor, e, Nat.mod_eq_of_lt j.isLt, true_or]
    · simp only [coordinateNeighbor, e, Nat.mod_eq_of_lt i.isLt, or_true]
  have he (x y : Site L) : adjacent .periodic x y = adjacent .free x y := by
    by_cases h1 : x.1 = y.1
    · by_cases h2 : x.2 = y.2
      · have e : x = y := Prod.ext h1 h2
        simp [adjacent, e]
      · simp only [adjacent, hc _ _ h2, h2, decide_false, Bool.false_and]
    · by_cases h2 : x.2 = y.2
      · simp only [adjacent, hc _ _ h1, h1, decide_false, Bool.false_and]
      · simp [adjacent, h1, h2]
  simp only [bonds, he]

/-- Equality at the level of the actual time-evolved matrices. -/
theorem smallMixed {L : ℕ} (h : 1 ≤ L) (h' : L < 3) (K g ε t : ℝ) :
    Mixed L .free K g ε t → Mixed L .periodic K g ε t := by
  have he : hamiltonian L .periodic K g = hamiltonian L .free K g := by
    simp only [hamiltonian, bondSum, smallBonds L h h']
  have aux (Q P : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
      (hQ : Q.IsHermitian) (hP : P.IsHermitian) (e : Q=P)
      (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
      gaussianStateEvolution hQ (pauliProposals L) t ρ - gibbsState Q hQ =
        gaussianStateEvolution hP (pauliProposals L) t ρ - gibbsState P hP := by
    subst P
    rfl
  intro hf ρ hp ht
  rw [aux _ _ _ (hamiltonian_isHermitian L .free K g) he]
  exact hf ρ hp ht

/-- Extend the explicit time bound to all accuracies and all positive side lengths. -/
theorem criticalClock (K g c C : ℝ)
    (h : ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ t : ℝ,
        c⁻¹ * Real.rpow ((L:ℝ)+2) C *
          ((L:ℝ)^2 / 2 * (Real.log 2+4*K+2*g) + Real.log (1/(2*ε))) ≤ t →
        Mixed L b K g ε t) :
    ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
      ∀ ε t : ℝ, 0 < ε → ε < 1 →
        c⁻¹ * Real.rpow ((L:ℝ)+2) C *
          ((L:ℝ)^2 / 2 * (Real.log 2+4*K+2*g) + Real.log (1/ε)) ≤ t →
        Mixed L b K g ε t := by
  intro L b hL ε t hε hε' ht
  have go (b' : Boundary)
      (ha : (b' = .free ∧ 1 ≤ L) ∨ (b' = .periodic ∧ 3 ≤ L)) : Mixed L b' K g ε t := by
    have hh := h L b' ha (ε/2) (by positivity) (by linarith) t
    rw [show 2*(ε/2) = ε by ring] at hh
    exact fun ρ hp hr => (hh ht ρ hp hr).trans (by linarith)
  cases b with
  | free => exact go _ (.inl ⟨rfl, hL⟩)
  | periodic =>
    rcases lt_or_ge L 3 with hsmall | hlarge
    · exact smallMixed hL hsmall K g ε t (go .free (.inl ⟨rfl, hL⟩))
    · exact go _ (.inr ⟨rfl, hlarge⟩)

/-- A single size-independent constant can serve as prefactor and exponent. -/
theorem polyBudget (u c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      c⁻¹ * Real.rpow ((L:ℝ)+2) A * ((L:ℝ)^2/2*u + Real.log (1/ε)) ≤
        C * Real.rpow ((L:ℝ)+2) C * (1 + Real.log (1/ε)) := by
  let B := |u|+1
  let C := max (c⁻¹ * B) (A+2)
  have hB : 1 ≤ B := le_add_of_nonneg_left (abs_nonneg _)
  have hp : 0 < B := by linarith
  have hCa : A+2 ≤ C := le_max_right _ _
  refine ⟨C, by linarith, ?_⟩
  intro L ε hε hε'
  let x := (L:ℝ) + 2
  let y := Real.log (1/ε)
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hε).mpr hε'.le)
  have hu : u/2 ≤ B := by unfold B; linarith [le_abs_self u,abs_nonneg u]
  have hl : (L:ℝ)^2 ≤ x^2 := by unfold x; nlinarith [Nat.cast_nonneg (α:=ℝ) L]
  have hx2 : 1 ≤ x^2 := one_le_pow₀ hx
  have hu' : (L:ℝ)^2/2*u ≤ B*x^2 := by
    rw [show (L:ℝ)^2/2*u = (u/2)*(L:ℝ)^2 by ring]
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hl hp.le)
  have hy' := le_mul_of_one_le_left hy (one_le_mul_of_one_le_of_one_le hB hx2)
  have hsum : (L:ℝ)^2/2*u + y ≤ B*x^2*(1+y) := by
    rw [mul_add, mul_one]
    exact add_le_add hu' hy'
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ c⁻¹ * x^A * (B*x^2*(1+y)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (c⁻¹*B) * x^(A+2) * (1+y) := by
      rw [Real.rpow_add hx0, Real.rpow_two]
      ring
    _ ≤ C * x^C * (1+y) := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hx hCa)
        (by positivity) (by unfold C; positivity)) (by positivity)

/-- Theorem 1.1(ii), lower bound, also at g = 0. -/
theorem criticalSlowdown (g : ℝ) (hg : 0 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      c * (L:ℝ)^2 / (Real.log L)^2 ≤ mixingTime L b (tfimThermalCriticalCoupling g) g (1/4) := by
  obtain ⟨c,hc,H⟩ := criticalLower hg
  exact ⟨c,hc,fun L b hL => lower (by omega)
    (tfim_thermalCriticalCoupling_pos hg).le hg (by norm_num) (H L b hL)⟩

/-- Theorem 1.1(ii), upper bound. -/
theorem criticalMixing (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime L b K g ε ≤ C * Real.rpow ((L:ℝ)+2) C * (1+Real.log (1/ε)) := by
  intro K
  obtain ⟨c,A,hc,hA,h⟩ := tfim_critical_polynomial_rates_proof g hg
  obtain ⟨C,hC,hp⟩ := polyBudget (Real.log 2 + 4*K + 2*g) c A hc hA
  refine ⟨C,hC,?_⟩
  intro L b hL ε hε hε'
  have he : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).mpr hε'.le)
  have ht : 0 ≤ C * Real.rpow ((L:ℝ)+2) C * (1+Real.log (1/ε)) :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
      (add_nonneg zero_le_one he)
  exact upper ht (criticalClock K g c A (fun n a ha => (h n a ha).2.2)
    L b hL ε _ hε hε' (hp L ε hε hε'))

end TFIMCKG.Mixing
