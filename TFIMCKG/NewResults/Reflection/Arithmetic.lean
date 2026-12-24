module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Data.Int.Interval

/-!
# Two consecutive lifts of the reflected shift

Appendix J.3.2, p. 124, L5003–5006. A shift missed by the difference
interval puts its endpoints in the same gap between lifts. Reflecting
about `a` gives a candidate pair in the sum interval. If the pair fails,
the second lift overshoots the right endpoint by a bounded amount.
-/

public section
namespace TFIMCKG

variable {w : ℕ} [NeZero w]

open scoped Fin.NatCast in
private theorem period_zsmul_one : (w : ℤ) • (1 : Fin w) = 0 := by
  rw [natCast_zsmul, nsmul_one, Fin.natCast_self]

open scoped Fin.NatCast in
private theorem lift_zsmul_one (t : Fin w) (l : ℤ) :
    ((t.val : ℤ) + l * w) • (1 : Fin w) = t := by
  rw [add_zsmul, mul_zsmul, period_zsmul_one, zsmul_zero, add_zero,
    natCast_zsmul, nsmul_one, Fin.cast_val_eq_self]

/-- If the interval between `x` and `y` misses residue `t`, its endpoints
are strictly between the same two consecutive representatives. -/
theorem reflection_missed_interval {x y : ℤ} {t : Fin w}
    (h : ∀ z ∈ Set.uIcc x y, z • (1 : Fin w) ≠ t) :
    ∃ l : ℤ, let r := (t.val : ℤ) + l * w
      x ∈ Set.Ioo r (r + w) ∧ y ∈ Set.Ioo r (r + w) := by
  have hw : 0 < (w : ℤ) := by
    have := NeZero.ne w
    omega
  let l := (x - t.val) / (w : ℤ)
  let r := (t.val : ℤ) + l * w
  have hr : r • (1 : Fin w) = t := lift_zsmul_one t l
  have hr' : (r + w) • (1 : Fin w) = t := by
    rw [add_zsmul, period_zsmul_one, add_zero, hr]
  have hx : r ≤ x := by
    have : l * (w : ℤ) ≤ x - t.val := Int.ediv_mul_le (x - t.val) hw.ne'
    omega
  have hx' : x < r + w := by
    have hu : x - t.val < (l + 1) * (w : ℤ) := Int.lt_ediv_add_one_mul_self _ hw
    rw [Int.add_mul, Int.one_mul] at hu
    omega
  refine ⟨l, ⟨lt_of_le_of_ne hx ?_, hx'⟩, ?_, ?_⟩
  · intro he
    exact h r (he.symm ▸ Set.left_mem_uIcc) hr
  · exact lt_of_not_ge fun hy => h r (Set.mem_uIcc_of_ge hy hx) hr
  · exact lt_of_not_ge fun hy => h (r + w) (Set.mem_uIcc_of_le hx'.le hy) hr'

/-- The strict reflected endpoint inequalities of L5004–5005, with one
common integer translate for the two bounds. -/
theorem reflection_endpoint_inequalities {a b u v : ℤ} {t : Fin w}
    (h : ∀ z ∈ Set.uIcc (a - u) (b - v), z • (1 : Fin w) ≠ t) :
    ∃ l : ℤ, a + u < 2 * a - t.val - l * w ∧
      2 * a - t.val - l * w + 2 * (b - a) - w < b + v := by
  obtain ⟨l, ⟨hx, -⟩, -, hy⟩ := reflection_missed_interval h
  exact ⟨l, by omega, by omega⟩

/-- Apart from a fixed exceptional set of shifts, a miss in the difference
interval gives two consecutive lifts of the reflected shift in the sum interval. -/
theorem reflection_two_residues {w : ℕ} [NeZero w] {a b : ℤ} (hab : a ≤ b) (u v : ℤ) :
    ∃ E : Finset (Fin w), E.card ≤ 2 * ((w : ℤ) - b + a).toNat + 2 ∧
      ∀ t : Fin w, t ∉ E →
        (∀ q ∈ Set.uIcc (a - u) (b - v), q • (1 : Fin w) ≠ t) →
        ∃ q : ℤ, q ∈ Set.uIcc (a + u) (b + v) ∧
          q + (w : ℤ) ∈ Set.uIcc (a + u) (b + v) ∧
          q • (1 : Fin w) = (2 * a) • (1 : Fin w) - t := by
  let d := w - (b - a).toNat
  have hd : d = ((w : ℤ) - b + a).toNat := by omega
  let I := Finset.Ioo (b + v) (b + v + 2 * (d : ℤ))
  refine ⟨I.image (fun z => (2 * a) • (1 : Fin w) - z • (1 : Fin w)), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    unfold I
    rw [Int.card_Ioo]
    omega
  intro t ht h
  obtain ⟨l, hlo, hhi⟩ := reflection_endpoint_inequalities h
  let q := 2 * a - t.val - l * w
  have hq : q • (1 : Fin w) = (2 * a) • (1 : Fin w) - t := by
    dsimp [q]
    rw [← sub_add_eq_sub_sub, sub_zsmul, lift_zsmul_one, sub_eq_add_neg]
  have hright : q + w ≤ b + v := by
    apply le_of_not_gt
    intro hover
    apply ht
    refine Finset.mem_image.mpr ⟨q + w, Finset.mem_Ioo.mpr ⟨hover, by omega⟩, ?_⟩
    rw [add_zsmul, period_zsmul_one, add_zero, hq, sub_sub_cancel]
  exact ⟨q, Set.mem_uIcc_of_le hlo.le (by omega),
    Set.mem_uIcc_of_le (by omega) hright, hq⟩

end TFIMCKG
