module
public import TFIMCKG.TransportOrderedProduct

/-! Scalar inequalities for the ordered local heat-filter estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem purificationHeat_loss_sq_le (x : ℝ) (hx : 0 ≤ x) :
    (1 - Real.exp (-x))^2 ≤ x := by
  have h₀ : 0 ≤ 1 - Real.exp (-x) := by
    rw [sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h₁ : 1 - Real.exp (-x) ≤ 1 := by have := (Real.exp_pos (-x)).le; linarith
  have h₂ : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  rw [pow_two]
  exact (mul_le_of_le_one_right h₀ h₁).trans h₂

theorem purificationHeat_energy_cap (ell t : ℝ) (ht : 0 < t) :
    ell * Real.exp (-2*t*ell) ≤ 1/(2*Real.exp 1*t) := by
  have hh : 2*t*ell ≤ Real.exp (2*t*ell-1) := by
    linarith [Real.add_one_le_exp (2*t*ell-1)]
  have h := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-2*t*ell)).le
  rw [←Real.exp_add] at h
  have ha : 2*t*ell-1 + (-2*t*ell) = -1 := by ring
  rw [ha,Real.exp_neg] at h
  apply (le_div_iff₀ (show 0 < 2*Real.exp 1*t by positivity)).mpr
  have hE := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hE
  nlinarith only [hE]

/-- The order comparison of regional forms and contraction under each
regional heat filter give the exact suffix estimate, with no hypothesis
that any two filters commute. -/
theorem purificationHeat_suffix_energy {V : Type*} (P : ℕ → V → V)
    (E : ℕ → V → ℝ) (hmono : ∀ {k l}, k ≤ l → ∀ v, E k v ≤ E l v)
    (hcontract : ∀ l v, E l (P l v) ≤ E l v) :
    ∀ k l (v : V), k ≤ l →
      E k ((List.range' k (l-k)).foldr (fun i w => P i w) v) ≤ E l v := by
  intro k l v hkl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_sub_cancel_left]
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons]
    exact (hcontract k _).trans ((hmono (Nat.le_succ k) _).trans
      (by simpa only [Nat.add_succ, Nat.succ_add] using ih (k+1) (by omega)))

theorem purificationHeat_ordered_suffix_bound {V : Type*} [SeminormedAddCommGroup V]
    (P : ℕ → V → V) (E : ℕ → V → ℝ) (t : ℕ → ℝ) (ht : ∀ l, 0 < t l)
    (hmono : ∀ {k l}, k ≤ l → ∀ v, E k v ≤ E l v)
    (hcontract : ∀ l v, E l (P l v) ≤ E l v)
    (hsmall : ∀ l v, ‖v - P l v‖^2 ≤ t l * E l v)
    (hlarge : ∀ l v, E l (P l v) ≤ ‖v‖^2 / (2*Real.exp 1*t l))
    (k j : ℕ) (hkj : k < j) (z : V) :
    let w := (List.range' (k+1) (j-(k+1))).foldr (fun i y => P i y) (P j z)
    ‖w - P k w‖ ≤ Real.sqrt (t k/(2*Real.exp 1*t j)) * ‖z‖ := by
  intro w
  have h₀ : E k w ≤ E j (P j z) :=
    (hmono (Nat.le_succ k) w).trans
      (purificationHeat_suffix_energy P E @hmono hcontract (k+1) j (P j z) hkj)
  have h₁ := (hsmall k w).trans (mul_le_mul_of_nonneg_left
    (h₀.trans (hlarge j z)) (ht k).le)
  have ha : 0 ≤ t k/(2*Real.exp 1*t j) :=
    div_nonneg (ht k).le (mul_nonneg (by positivity) (ht j).le)
  have hsq : (Real.sqrt (t k/(2*Real.exp 1*t j)) * ‖z‖)^2 =
      t k * (‖z‖^2 / (2*Real.exp 1*t j)) := by
    rw [mul_pow,Real.sq_sqrt ha]
    ring
  exact le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity) (by rw [hsq]; exact h₁)

end TFIMCKG
