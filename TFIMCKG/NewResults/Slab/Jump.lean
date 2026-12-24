module

public import TFIMCKG.NewResults.Slab.Arc
public import TFIMCKG.NewResults.Slab.Color

/-!
# Counting jumps of periodic color histories

Finite periodic version of the same-rod upper estimate in Appendix L.1.2,
p. 154, L5713. A history is determined by its initial color and jump set.
Allowing all subsets of time edges gives an upper bound, since it drops
the parity condition for returning to the initial color.
-/

public section
namespace TFIMCKG

variable {M : ℕ} {q v : ℝ}

private theorem eq_of_zero_eq_of_slabJumps_eq {c d : Fin (M + 1) → Bool}
    (h0 : c 0 = d 0) (hj : slabJumps c = slabJumps d) : c = d := by
  funext t
  induction t using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hstep : ∀ x y z : Bool, (x ≠ y ↔ x ≠ z) → y = z := by decide
    apply hstep (d i.castSucc)
    rw [← Fin.coeSucc_eq_succ, ← ih, ← mem_slabJumps, hj, mem_slabJumps, ih]

private theorem sum_pow_card_fin_le_exp (hq : 0 ≤ q) (hMq : (M + 1 : ℝ) * q ≤ v) :
    (∑ s : Finset (Fin (M + 1)), q ^ s.card) ≤ Real.exp v := by
  have h := Finset.prod_add_one (f := fun _ : Fin (M + 1) => q) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h]
  refine (pow_le_pow_left₀ (add_nonneg hq zero_le_one) (Real.add_one_le_exp q) _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
  exact hMq

/-- Requiring a fixed set of jumps costs one factor of `q` per prescribed edge.
Deleting those edges from the encoding avoids division even at `q = 0`. -/
theorem sum_pow_card_slabJumps_of_subset_le (s : Finset (Fin (M + 1)))
    (hq : 0 ≤ q) (_hv : 0 ≤ v) (hMq : (M + 1 : ℝ) * q ≤ v) :
    (∑ c : Fin (M + 1) → Bool, if s ⊆ slabJumps c then q ^ (slabJumps c).card else 0) ≤
      2 * Real.exp v * q ^ s.card := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ p : Bool × Finset (Fin (M + 1)), q ^ p.2.card * q ^ s.card := by
      refine Finset.sum_le_sum_of_injOn (fun c => (c 0, slabJumps c \ s)) ?_
        (Finset.subset_univ _) ?_ ?_
      · intro c hc d hd he
        apply eq_of_zero_eq_of_slabJumps_eq (congrArg Prod.fst he)
        exact Finset.superset_injOn_sdiff s (Finset.mem_filter.mp hc).2
          (Finset.mem_filter.mp hd).2 (congrArg Prod.snd he)
      · intro c hc
        dsimp only
        rw [← pow_add, Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hc).2]
      · exact fun _ _ _ => mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _)
    _ = 2 * (∑ t : Finset (Fin (M + 1)), q ^ t.card) * q ^ s.card := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_pow_card_fin_le_exp hq hMq) (by norm_num))
      (pow_nonneg hq _)

/-- Total weight of all periodic color histories on the time mesh. -/
theorem sum_pow_card_slabJumps_le (M : ℕ) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hMq : (M + 1 : ℝ) * q ≤ v) :
    (∑ c : Fin (M + 1) → Bool, q ^ (slabJumps c).card) ≤ 2 * Real.exp v := by
  simpa only [Finset.empty_subset, ite_true, Finset.card_empty, pow_zero, mul_one] using
    sum_pow_card_slabJumps_of_subset_le ∅ hq hv hMq

/-- Opposite colors at two contacts require a jump on a shortest connecting arc. -/
theorem sum_ite_ne_pow_card_slabJumps_le (a b : Fin (M + 1)) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hMq : (M + 1 : ℝ) * q ≤ v) :
    (∑ c : Fin (M + 1) → Bool, if c a ≠ c b then q ^ (slabJumps c).card else 0) ≤
      (2 * Real.exp v) * (q * (slabDist a b : ℝ)) := by
  calc
    _ ≤ ∑ c : Fin (M + 1) → Bool, ∑ k ∈ slabSteps a b,
        if k ∈ slabJumps c then q ^ (slabJumps c).card else 0 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hn (k : Fin (M + 1)) (_ : k ∈ slabSteps a b) :
          0 ≤ if k ∈ slabJumps c then q ^ (slabJumps c).card else 0 :=
        ite_nonneg (pow_nonneg hq _) le_rfl
      split
      · rename_i h
        obtain ⟨k, hk, hc⟩ := exists_ne_succ_of_ne c h
        simpa only [ite_eq_left ((mem_slabJumps c k).mpr hc)] using Finset.single_le_sum hn hk
      · exact Finset.sum_nonneg hn
    _ = ∑ k ∈ slabSteps a b, ∑ c : Fin (M + 1) → Bool,
        if k ∈ slabJumps c then q ^ (slabJumps c).card else 0 := Finset.sum_comm
    _ ≤ ∑ _k ∈ slabSteps a b, 2 * Real.exp v * q := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] using
        sum_pow_card_slabJumps_of_subset_le {k} hq hv hMq
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_slabSteps, mul_comm, mul_assoc]

end TFIMCKG
