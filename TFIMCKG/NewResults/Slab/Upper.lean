module

public import TFIMCKG.NewResults.Slab.Local
public import TFIMCKG.NewResults.Slab.Jump

/-!
# Upper bound for two prescribed opposite colors

In Appendix L.1.2, p. 154, L5712–L5713, opposite colors on the same
rod force a jump between the two contacts. On the periodic mesh this
costs one jump factor times the length of a shortest arc. The trace
on the other rod can be summed without restrictions.
-/

public section
namespace TFIMCKG

variable {L M : ℕ} {g : ℝ} {i j : Site L}

private theorem slabPaint_of_notMem_slabExterior (hij : i ≠ j)
    (c : SpinConfig (FKTrotterVertex L M)) (p : SlabTraces M)
    (a : FKTrotterVertex L M) (ha : a ∉ slabExterior i j) :
    slabPaint i j c p a = (if a.1 = i then p.1 else p.2) a.2 := by
  obtain ⟨x, t⟩ := a
  by_cases hx : x = i
  · subst x
    simpa only [ite_true] using slabPaint_left i j c p t
  · have hxj : x = j := by_contra fun h => ha ⟨hx, h⟩
    subst x
    simpa only [ite_eq_right hij.symm] using slabPaint_right hij c p t

/-- Total bare mass of the two prescribed contact colors in the local comparison. -/
theorem sum_slabTraceMass_mul_ite_slabPaint_le (hg : 0 < g) (hij : i ≠ j)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M)
    (ha : a ∉ slabExterior i j) (hz : z ∉ slabExterior i j) :
    (∑ p : SlabTraces M, slabTraceMass (slabJumpRate M g) p *
      (if slabPaint i j c p a = h ∧ slabPaint i j c p z = !h then 1 else 0)) ≤
      (2 * Real.exp (4 * g)) ^ 2 *
        (if a.1 = z.1 then slabJumpRate M g * (slabDist a.2 z.2 : ℝ) else 1) := by
  let q := slabJumpRate M g
  let w (x : SlabTrace M) := q ^ (slabJumps x).card
  let P (x : SlabTrace M) := a.1 = z.1 → x a.2 ≠ x z.2
  have hq : 0 < q := slabJumpRate_pos M hg
  have hv : 0 ≤ 4 * g := by positivity
  have hsum := sum_pow_card_slabJumps_le M hq.le hv (slabJumpRate_upper M hg)
  have hP : (∑ x, if P x then w x else 0) ≤ (2 * Real.exp (4 * g)) *
      (if a.1 = z.1 then q * (slabDist a.2 z.2 : ℝ) else 1) := by
    by_cases he : a.1 = z.1
    · simpa only [P, w, he, true_implies, ite_true] using
        sum_ite_ne_pow_card_slabJumps_le a.2 z.2 hq.le hv (slabJumpRate_upper M hg)
    · simpa only [P, w, he, false_implies, ite_true, ite_false, mul_one] using hsum
  calc
    _ ≤ ∑ p : SlabTraces M, slabTraceMass q p *
          (if P (if a.1 = i then p.1 else p.2) then 1 else 0) := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
        (slabTraceMass_pos hq p).le
      split
      · rename_i hcolors
        obtain ⟨ha', hz'⟩ := hcolors
        have hp : P (if a.1 = i then p.1 else p.2) := by
          intro he
          rw [slabPaint_of_notMem_slabExterior hij c p a ha] at ha'
          rw [slabPaint_of_notMem_slabExterior hij c p z hz, ← he] at hz'
          rw [ha', hz']
          exact (Bool.not_ne_self h).symm
        exact le_of_eq (ite_eq_left hp).symm
      · exact ite_nonneg zero_le_one le_rfl
    _ = (∑ x, w x) * ∑ x, if P x then w x else 0 := by
      rw [Fintype.sum_mul_sum]
      by_cases hi : a.1 = i
      · rw [Fintype.sum_prod_type_right]
        simp only [hi, ite_true, slabTraceMass, w, mul_ite, mul_one, mul_zero,
          mul_comm (q ^ _) (q ^ _)]
      · rw [Fintype.sum_prod_type]
        simp only [hi, ite_false, slabTraceMass, w, mul_ite, mul_one, mul_zero]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul hsum hP
        (Finset.sum_nonneg fun x _ => ite_nonneg (pow_nonneg hq.le _) le_rfl) (by positivity)

/-- Mesh-scaled form with the left-hand side of `SlabLocalEstimate`. -/
theorem mul_sum_slabTraceMass_mul_ite_slabPaint_le (hg : 0 < g) (hij : i ≠ j)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M)
    (ha : a ∉ slabExterior i j) (hz : z ∉ slabExterior i j) :
    (↑(M+1 : ℕ) : ℝ) * (∑ p : SlabTraces M, slabTraceMass (slabJumpRate M g) p *
      (if slabPaint i j c p a = h ∧ slabPaint i j c p z = !h then 1 else 0)) ≤
      (↑(M+1 : ℕ) : ℝ) * ((2 * Real.exp (4 * g)) ^ 2 *
        (if a.1 = z.1 then slabJumpRate M g * (slabDist a.2 z.2 : ℝ) else 1)) :=
  mul_le_mul_of_nonneg_left
    (sum_slabTraceMass_mul_ite_slabPaint_le hg hij c h a z ha hz) (Nat.cast_nonneg _)

end TFIMCKG
