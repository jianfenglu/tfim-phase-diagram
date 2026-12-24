module

public import TFIMCKG.NewResults.Mask.Double
public import TFIMCKG.FiniteFKAssociation
import TFIMCKG.ExteriorWeylBasis

/-!
# Signed partitions and FK consistency

Appendix I.3.1, p. 110, L4595–4602. For a fixed finite graph, the ratio of
the twisted and ordinary partitions is the free FK probability that a single
spin labeling realizes the prescribed relation on every open edge. These
events decrease as bonds open. Their intersection implies consistency of
the sum of the two twists.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} (s d : E → V)

/-- The spins differ across an occupied edge exactly when its twist is true. -/
def fkTwistCompatible (p ω : E → Bool) (x : SpinConfig V) : Prop :=
  ∀ e, ω e = true → x (s e) = (x (d e) ^^ p e)

/-- Closing edges preserves a compatible labeling. -/
theorem fkTwistCompatible_antitone (p : E → Bool) :
    Antitone (fun ω => ∃ x, fkTwistCompatible s d p ω x) := by
  rintro a b h ⟨x, hx⟩
  exact ⟨x, fun e he => hx e (Bool.le_iff_imp.mp (h e) he)⟩

/-- XOR of the two labelings solves the summed constraints. -/
theorem fkTwistCompatible_xor {p q ω : E → Bool}
    (hp : ∃ x, fkTwistCompatible s d p ω x) (hq : ∃ y, fkTwistCompatible s d q ω y) :
    ∃ z, fkTwistCompatible s d (fun e => p e ^^ q e) ω z := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  refine ⟨exteriorSpinXor x y, fun e he => ?_⟩
  simp only [exteriorSpinXor, hx e he, hy e he, Bool.xor_assoc, Bool.xor_left_comm (p e)]

/-- Read the spin at the destination with the specified flip. Applying
Edwards–Sokal to this fixed labeling preserves every unsigned bond factor. -/
private theorem fkSpinWeight_twist_eq_sum [Fintype E] (J : E → ℝ)
    (p : E → Bool) (x : SpinConfig V) :
    fkSpinWeight s d (sheetSign p * J) x =
      (∏ e, Real.exp (J e)) * ∑ ω, if fkTwistCompatible s d p ω x then fkBondWeight J ω else 0 := by
  let S (e : E) := (s e, false)
  let D (e : E) := (d e, p e)
  let y (v : V × Bool) := x v.1 ^^ v.2
  have he : fkSpinWeight s d (sheetSign p * J) x = fkSpinWeight S D J y := by
    refine Finset.prod_congr rfl fun e _ => ?_
    cases h : p e <;> simp [S, D, y, sheetSign, h]
  rw [he, fkSpinWeight_eq_sum_fkJointWeight]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ => ?_)
  have hc : fkColorCompatible S D ω y ↔ fkTwistCompatible s d p ω x := by
    simp only [fkColorCompatible, fkTwistCompatible, S, D, y, Bool.xor_false]
  rw [fkJointWeight, hc]

/-- A consistent twist has exactly two choices per FK cluster, even when
the bond configuration itself has zero weight. XOR with any one solution
identifies the ordinary cluster colorings with all solutions. -/
theorem card_fkTwistCompatible [Fintype V] (p ω : E → Bool) :
    Fintype.card {x // fkTwistCompatible s d p ω x} =
      if ∃ x, fkTwistCompatible s d p ω x then
        2 ^ Fintype.card (Quotient (fkClusterSetoid s d ω)) else 0 := by
  split
  next h =>
    obtain ⟨y, hy⟩ := h
    have hi : Function.Involutive (fun x => exteriorSpinXor x y) :=
      fun x => ((exterior_spin_xor_relation _ x y).mpr rfl).symm
    have hx (x) : fkColorCompatible s d ω x ↔ fkTwistCompatible s d p ω (exteriorSpinXor x y) := by
      refine forall_congr' fun e => forall_congr' fun he => ?_
      simp only [exteriorSpinXor, hy e he, Bool.xor_assoc, Bool.xor_left_inj]
    let e := Equiv.subtypeEquiv (hi.toPerm _) (p := fkColorCompatible s d ω)
      (q := fkTwistCompatible s d p ω) hx
    rw [← Fintype.card_congr e, Fintype.card_congr (fkClusterColorEquiv s d ω),
      Fintype.card_fun, Fintype.card_bool]
  next h =>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h ⟨x.val, x.property⟩⟩

variable [Fintype V] [Fintype E]

/-- Summing the twisted colorings retains the whole free FK marginal
on consistent configurations and gives zero on all others. -/
theorem sum_fkTwistCompatible (J : E → ℝ) (p ω : E → Bool) :
    (∑ x, if fkTwistCompatible s d p ω x then fkBondWeight J ω else 0) =
      fkFreeBondMarginal s d J ω * (if ∃ x, fkTwistCompatible s d p ω x then 1 else 0) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    card_fkTwistCompatible, fkFreeBondMarginal, fkFreeBondWeight_eq_two_pow_clusters]
  split <;> simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, mul_zero, mul_one]

/-- The signed-to-ordinary partition ratio is exactly the free FK average
of the consistency indicator. Both partitions have the same edge prefactor. -/
theorem exp_fieldLogZ_twist_sub_eq_fkFreeAverage [inst : DecidableEq V] (J : E → ℝ) (p : E → Bool) :
    Real.exp (fieldLogZ s d (sheetSign p * J) 0 - fieldLogZ s d J 0) =
      fkFreeAverage s d J (fun ω => if ∃ x, fkTwistCompatible s d p ω x then 1 else 0) := by
  rw [Real.exp_sub, fieldLogZ, fieldLogZ,
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))]
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  -- The legacy FK marginal sums spins with classical decidable equality.
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  simp_rw [fkSpinWeight_twist_eq_sum, fkSpinWeight_eq_sum_fkJointWeight, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Finset.prod_pos (fun e _ => Real.exp_pos (J e))).ne',
    Finset.sum_comm, Finset.sum_comm (f := fun x ω => fkJointWeight s d J ω x)]
  simp_rw [sum_fkTwistCompatible]
  rfl

variable {J : E → ℝ}

/-- FKG for two decreasing nonnegative tests. Both tests move to the
intersection in the four-functions inequality. -/
theorem fkFreeAverage_mul_le_of_antitone (hJ : 0 ≤ J) {f g : (E → Bool) → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Antitone f) (hn : Antitone g) :
    fkFreeAverage s d J f * fkFreeAverage s d J g ≤ fkFreeAverage s d J (f * g) := by
  let μ := fkFreeBondMarginal s d J
  have hμ : 0 ≤ μ := fkFreeBondMarginal_nonneg s d J hJ
  have hZ := fkFreePartition_pos s d J hJ
  unfold fkFreeAverage
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hZ hZ), ← mul_assoc, div_mul_cancel₀ _ hZ.ne']
  refine four_functions_theorem_univ (μ * f) (μ * g) (μ * (f * g)) μ
    (mul_nonneg hμ hf) (mul_nonneg hμ hg) (mul_nonneg hμ (mul_nonneg hf hg)) hμ fun a b => ?_
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm, mul_right_comm (μ (a ⊓ b))]
  exact mul_le_mul (fkFreeBondMarginal_logsupermodular s d J hJ a b)
    (mul_le_mul (hm inf_le_left) (hn inf_le_right) (hg b) (hf _))
    (mul_nonneg (hf _) (hg _)) (mul_nonneg (hμ _) (hμ _))

/-- Consistency of each twist is decreasing, and their intersection
implies consistency of their sum. -/
theorem fkFreeAverage_twist_mul_le (hJ : 0 ≤ J) (p q : E → Bool) :
    fkFreeAverage s d J (fun ω => if ∃ x, fkTwistCompatible s d p ω x then 1 else 0) *
      fkFreeAverage s d J (fun ω => if ∃ x, fkTwistCompatible s d q ω x then 1 else 0) ≤
    fkFreeAverage s d J
      (fun ω => if ∃ x, fkTwistCompatible s d (fun e => p e ^^ q e) ω x then 1 else 0) := by
  let f (r ω : E → Bool) : ℝ := if ∃ x, fkTwistCompatible s d r ω x then 1 else 0
  have hf (r ω : E → Bool) : 0 ≤ f r ω := ite_nonneg zero_le_one le_rfl
  have hm (r : E → Bool) : Antitone (f r) := by
    intro a b hab
    by_cases h : ∃ x, fkTwistCompatible s d r b x
    · simp only [f, ite_eq_left h, ite_eq_left (fkTwistCompatible_antitone s d r hab h), le_rfl]
    · simpa only [f, ite_eq_right h] using hf r a
  refine (fkFreeAverage_mul_le_of_antitone s d hJ (hf p) (hf q) (hm p) (hm q)).trans ?_
  unfold fkFreeAverage
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (fkFreeBondMarginal_nonneg s d J hJ ω))
    (fkFreePartition_pos s d J hJ).le
  change f p ω * f q ω ≤ f (fun e => p e ^^ q e) ω
  by_cases hp : ∃ x, fkTwistCompatible s d p ω x
  · by_cases hq : ∃ x, fkTwistCompatible s d q ω x
    · simp only [f, ite_eq_left hp, ite_eq_left hq, ite_eq_left (fkTwistCompatible_xor s d hp hq),
        mul_one, le_rfl]
    · simpa only [f, ite_eq_right hq, mul_zero] using hf (fun e => p e ^^ q e) ω
  · simpa only [f, ite_eq_right hp, zero_mul] using hf (fun e => p e ^^ q e) ω

/-- The two signed partition ratios multiply to at most the ratio for
the mod-two sum of their twists. -/
theorem fieldLogZ_twist_add_le [inst : DecidableEq V] (hJ : 0 ≤ J) (p q : E → Bool) :
    fieldLogZ s d (sheetSign p * J) 0 + fieldLogZ s d (sheetSign q * J) 0 ≤
      fieldLogZ s d (sheetSign (fun e => p e ^^ q e) * J) 0 + fieldLogZ s d J 0 := by
  have h := fkFreeAverage_twist_mul_le s d hJ p q
  rw [← exp_fieldLogZ_twist_sub_eq_fkFreeAverage, ← exp_fieldLogZ_twist_sub_eq_fkFreeAverage,
    ← exp_fieldLogZ_twist_sub_eq_fkFreeAverage, ← Real.exp_add, Real.exp_le_exp] at h
  rw [sub_add_sub_comm, ← sub_sub, sub_le_sub_iff_right, sub_le_iff_le_add] at h
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  exact h

end TFIMCKG
