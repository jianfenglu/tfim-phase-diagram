module
public import TFIMCKG.FieldCutTranslatedVolume
/-! A uniform finite-volume perturbation estimate for the actual longitudinal
ghost magnetization. The Trotter weight comparison retains normalization;
the total longitudinal change is counted once, not once per time slice. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def fieldCutLogWeight {V E : Type*} [Fintype E]
    (s d : E → V) (J : E → ℝ) (a : V → Bool) : ℝ :=
  ∑ e, J e * spin (a (s e)) * spin (a (d e))

theorem fieldCutSpinWeight_eq_exp {V E : Type*} [Fintype E]
    (s d : E → V) (J : E → ℝ) (a : V → Bool) :
    fkSpinWeight s d J a = Real.exp (fieldCutLogWeight s d J a) := by
  rw [fieldCutLogWeight, Real.exp_sum]
  rfl

def fieldCutWeightedMean {A : Type*} [Fintype A] (W F : A → ℝ) : ℝ :=
  ∑ a, (W a / ∑ z, W z) * F a

theorem fieldCutWeightedMean_exp_compare {A : Type*} [Fintype A] [Nonempty A]
    (U V F : A → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a, |U a - V a| ≤ δ)
    (hF : ∀ a, |F a| ≤ 1) :
    |fieldCutWeightedMean (fun a => Real.exp (U a)) F -
      fieldCutWeightedMean (fun a => Real.exp (V a)) F| ≤ Real.exp (2*δ) - 1 := by
  let W (a : A) := Real.exp (U a)
  let Z (a : A) := Real.exp (V a)
  let T := ∑ a, W a
  let S := ∑ a, Z a
  have hT : 0 < T := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hS : 0 < S := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hw (a : A) : W a ≤ Real.exp δ * Z a := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp (h a)).2; linarith)
  have hz (a : A) : Z a ≤ Real.exp δ * W a := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp (h a)).1; linarith)
  have hwT : T ≤ Real.exp δ * S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hw a)
  have hzS : S ≤ Real.exp δ * T := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hz a)
  let r := Real.exp (2*δ)
  have hr : 1 ≤ r := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have ha (a : A) : W a / T ≤ r * (Z a / S) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hT hS]
    calc
      W a * S ≤ (Real.exp δ * Z a) * (Real.exp δ * T) :=
        mul_le_mul (hw a) hzS hS.le (by positivity)
      _ = r * Z a * T := by dsimp [r]; rw [two_mul, Real.exp_add]; ring
  have hb (a : A) : Z a / S ≤ r * (W a / T) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hS hT]
    calc
      Z a * T ≤ (Real.exp δ * W a) * (Real.exp δ * S) :=
        mul_le_mul (hz a) hwT hT.le (by positivity)
      _ = r * W a * S := by dsimp [r]; rw [two_mul, Real.exp_add]; ring
  have hpoint (a : A) : |W a / T - Z a / S| ≤ (r-1) * (Z a / S) := by
    have hpos : 0 ≤ W a / T := div_nonneg (Real.exp_pos _).le hT.le
    rcases le_total (W a / T) (Z a / S) with hh|hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
      have hd := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr)
      linarith only [hb a, hd]
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith only [ha a]
  change |(∑ a, W a / T * F a) - ∑ a, Z a / S * F a| ≤ r - 1
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ a, |(W a / T - Z a / S) * F a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (r-1) * (Z a / S) := by
      apply Finset.sum_le_sum; intro a _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hF a)).trans (hpoint a)
    _ = r-1 := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change (r-1) * (S / S) = r-1
      rw [div_self hS.ne', mul_one]

private theorem fieldCutWeightedMean_swap {A : Type*} [Fintype A] (W F : A → ℝ) :
    (∑ a, F a * W a) / (∑ a, W a) = fieldCutWeightedMean W F := by
  unfold fieldCutWeightedMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

set_option maxHeartbeats 900000 in
theorem ghostTrotterMean_weight_formula {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (M : ℕ) (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (z : V) (t : Fin (M+1)) :
    ghostTrotterMean M s d h J B g z t =
      fieldCutWeightedMean
        (fun a => Real.exp (fieldCutLogWeight (ghostTrotterSrc s h) (ghostTrotterDst d)
          (ghostTrotterStrength M J g B) a))
        (fun a => spin (a (.inr ())) * spin (a (.inl (z,t)))) := by
  let S := ghostTrotterSrc (n := M) s h
  let D := ghostTrotterDst (H := H) (n := M) d
  let A := ghostTrotterStrength (V := V) M J g B
  let x : GhostTrotterVertex V M := .inr ()
  let y : GhostTrotterVertex V M := .inl (z,t)
  calc
    _ = (∑ a, (spin (a x) * spin (a y)) * fkSpinWeight S D A a) /
        (∑ a, fkSpinWeight S D A a) := by
      have he := (fkFreeSpin_twoPoint_eq_connection S D A x y).symm
      change ghostTrotterMean M s d h J B g z t = _ at he
      convert he using 2 <;> apply Finset.sum_congr (by ext a; simp only [Finset.mem_univ]) <;> intro a _ <;> rfl
    _ = fieldCutWeightedMean (fkSpinWeight S D A) (fun a => spin (a x) * spin (a y)) :=
      fieldCutWeightedMean_swap _ _
    _ = _ := congrArg (fun W => fieldCutWeightedMean W (fun a => spin (a x) * spin (a y)))
      (funext (fieldCutSpinWeight_eq_exp S D A))

theorem ghostTrotter_logWeight_compare {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (M : ℕ) (s d : E → V) (h : H → V) (J : E → ℝ) (B C : H → ℝ)
    (g : ℝ) (a : GhostTrotterVertex V M → Bool) :
    |fieldCutLogWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B) a -
      fieldCutLogWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g C) a| ≤
        ∑ x, |B x - C x| := by
  unfold fieldCutLogWeight
  rw [← Finset.sum_sub_distrib, Fintype.sum_sum_type]
  simp only [ghostTrotterSrc, ghostTrotterDst, ghostTrotterStrength, sub_self, Finset.sum_const_zero, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [← sub_mul, ← sub_div, abs_mul, abs_div]
  have hspin (i : Bool) : |spin i| = 1 := by cases i <;> norm_num [spin]
  simp_rw [hspin, mul_one]
  rw [abs_of_pos (show 0 < (M:ℝ)+1 by positivity), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Exact normalized perturbation price on a fixed spatial set. In particular
it is independent of the outer volume and the imaginary-time mesh. -/
theorem ghostPinnedQuantumMean_field_compare {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (s d : E → V) (h : H → V) (J : E → ℝ) (B C : H → ℝ)
    (g : ℝ) (hg : 0 < g) (z : V) :
    |ghostPinnedQuantumMean s d h J B g z - ghostPinnedQuantumMean s d h J C g z| ≤
      Real.exp (2 * ∑ x, |B x - C x|) - 1 := by
  refine le_of_tendsto' ((ghost_trotterMean_tendsto_pinnedQuantum s d h J B g hg z).sub
    (ghost_trotterMean_tendsto_pinnedQuantum s d h J C g hg z)).abs (fun M => ?_)
  change |ghostTrotterMean M s d h J B g z 0 - ghostTrotterMean M s d h J C g z 0| ≤ _
  rw [ghostTrotterMean_weight_formula, ghostTrotterMean_weight_formula]
  refine fieldCutWeightedMean_exp_compare _ _ _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (ghostTrotter_logWeight_compare M s d h J B C g) ?_
  intro a
  rw [abs_mul]
  cases a (.inr ()) <;> cases a (.inl (z,0)) <;> norm_num [spin]

end TFIMCKG
