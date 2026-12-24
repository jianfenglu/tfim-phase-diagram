module

public import TFIMCKG.NewResults.Blocks.Leaf

/-!
# Polynomial cost of the two-child block recursion

Appendix K.4.2, pp. 151–152, L5672–5674. Both children lose a fixed
fraction of the sites. A power of the number of sites plus one absorbs
the split cost and also covers the empty block. The geometric construction
and uniform cross-ratio estimate enter through the recursion hypothesis.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

/-- Each nonterminal block in the family admits a split with two smaller
children in the family and a common multiplicative cross-ratio bound. -/
def BlockRecursion (w : (I → Y) → ℝ) (R : Finset I → Prop) (D : ℝ) : Prop :=
  ∀ S : Finset I, R S → 9 < S.card → ∃ U V : Finset I,
    U ⊆ S ∧ V ⊆ S ∧ R (S \ U) ∧ R (S \ V) ∧
    8 * (S \ U).card ≤ 7 * S.card ∧ 8 * (S \ V).card ≤ 7 * S.card ∧
    BlockCross w S U V D

/-- The cost of the recursion is polynomial in the cardinality of the root. -/
theorem BlockRecursion.poincare {w : (I → Y) → ℝ} {R : Finset I → Prop} {D A : ℝ}
    (h : BlockRecursion w R D) (hw : ∀ z, 0 < w z) (hD : 1 ≤ D) (hA : 1 ≤ A)
    (hleaf : ∀ T : Finset I, T.card ≤ 9 → BlockPoincare w T A)
    {p : ℕ} (hp : 12 * D ≤ (16 / 15 : ℝ)^p) {S : Finset I} (hS : R S) :
    BlockPoincare w S (A * (S.card + 1 : ℝ)^p) := by
  have hA₀ := zero_le_one.trans hA
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases le_or_gt S.card 9 with hs | hs
    · exact (hleaf S hs).mono hw (le_mul_of_one_le_right hA₀
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    obtain ⟨U, V, hU, hV, hRU, hRV, hcU, hcV, hc⟩ := h S hS hs
    let B := (15 / 16 : ℝ) * (S.card + 1 : ℝ)
    have child (T : Finset I) (hR : R (S \ T)) (ht : 8 * (S \ T).card ≤ 7 * S.card) :
        BlockPoincare w (S \ T) (A * B^p) := by
      have hsub : S \ T ⊂ S :=
        ⟨Finset.sdiff_subset, fun he => by have := Finset.card_le_card he; omega⟩
      refine (ih _ hsub hR).mono hw (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ p) hA₀)
      have hr : 16 * ((S \ T).card + 1 : ℝ) ≤ 15 * (S.card + 1 : ℝ) := by
        exact_mod_cast (show 16 * ((S \ T).card + 1) ≤ 15 * (S.card + 1) by omega)
      dsimp only [B]
      linarith only [hr]
    refine (BlockPoincare.split hU hV (child U hRU hcU) (child V hRV hcV) hw hD hc).mono hw ?_
    refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ A * B^p)).trans_eq ?_
    rw [mul_left_comm, ← mul_pow, show (16 / 15 : ℝ) * B = S.card + 1 by dsimp only [B]; ring]

/-- A common split bound on arbitrarily fine meshes gives the same polynomial
rate in the continuum. The admissible family may vary with the mesh. -/
theorem rod_polynomial_gap_of_block_recursion_of_inputs {K g D : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hD : 1 ≤ D)
    (hrec : ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∃ᶠ n in atTop, ∃ R : Finset (Site L) → Prop, R Finset.univ ∧
        BlockRecursion (rodGridWeight L b K g (rodGridIndex n)) R D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (12 * D) (by norm_num : 1 < (16 / 15 : ℝ))
  have hp₀ : 0 < p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hp
    linarith only [hD, hp]
  let A := (12 * Real.exp (16 * K))^9
  have hbase : 1 ≤ 12 * Real.exp (16 * K) := by
    linarith only [Real.one_le_exp (by positivity : 0 ≤ 16 * K)]
  have hA : 1 ≤ A := one_le_pow₀ hbase
  refine ⟨A⁻¹, ((2 * p : ℕ) : ℝ), by positivity, by positivity, ?_⟩
  intro L b hadm
  change A⁻¹ * ((L : ℝ) + 2)^(-((2 * p : ℕ) : ℝ)) ≤ _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul, ← mul_inv]
  refine inv_le_rodHeatBathGap_of_block _ hg (by positivity) ((hrec L b hadm).mono ?_)
  rintro n ⟨R, hroot, hsplit⟩
  have hw := rodGridWeight_pos (L := L) (M := rodGridIndex n) b K g
  have hleaf (T : Finset (Site L)) (hT : T.card ≤ 9) :
      BlockPoincare (rodGridWeight L b K g (rodGridIndex n)) T A :=
    (rodGridWeight_leaf b hK g T).mono hw (pow_le_pow_right₀ hbase hT)
  refine (hsplit.poincare hw hD hA hleaf hp.le hroot).mono hw ?_
  rw [Finset.card_univ, card_site, Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) (zero_le_one.trans hA)
  linarith only [Nat.cast_nonneg (α := ℝ) L]

end TFIMCKG
