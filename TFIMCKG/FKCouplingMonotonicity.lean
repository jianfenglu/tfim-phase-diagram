module
public import TFIMCKG.FiniteFKAssociation

/-! Exact ferromagnetic comparison including zero-strength edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology
variable {V E : Type*} [Fintype V] [Fintype E]

private def positiveFKRatio (J J' : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then (1-Real.exp (-2*J' e))/(1-Real.exp (-2*J e))
    else Real.exp (-2*J' e)/Real.exp (-2*J e)

private theorem posOpen {a : ℝ} (ha : 0<a) : 0 < 1-Real.exp (-2*a) := by
  rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
  linarith

private theorem positiveFKRatio_nonnegative (J J' : E → ℝ) (h : ∀ e, 0 < J e)
    (h' : ∀ e, 0 < J' e) (ω : E → Bool) :
    0 ≤ positiveFKRatio J J' ω := by
  unfold positiveFKRatio
  apply Finset.prod_nonneg
  intro e _
  split
  · exact div_nonneg (posOpen (h' e)).le (posOpen (h e)).le
  · positivity

private theorem positiveFKRatio_mono (J J' : E → ℝ) (h : ∀ e, 0 < J e)
    (hmono : ∀ e, J e ≤ J' e) : Monotone (positiveFKRatio J J') := by
  intro a b hab
  unfold positiveFKRatio
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro e _
    split
    · exact div_nonneg (posOpen ((h e).trans_le (hmono e))).le (posOpen (h e)).le
    · positivity
  · intro e _
    have he := hab e
    cases ha : a e <;> cases hb : b e
    · simp
    · have hExp : Real.exp (-2 * J' e) ≤ Real.exp (-2 * J e) := by
        apply Real.exp_le_exp.2
        linarith [hmono e]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact (div_le_one (Real.exp_pos _)).2 hExp |>.trans
        ((one_le_div (posOpen (h e))).2 (by linarith))
    · rw [ha,hb] at he
      exact False.elim ((by decide : ¬ (true : Bool) ≤ false) he)
    · simp

private theorem fkFreeBondMarginal_positiveRatio (s d : E → V) (J J' : E → ℝ)
    (h : ∀ e, 0 < J e) (ω : E → Bool) :
    fkFreeBondMarginal s d J ω * positiveFKRatio J J' ω = fkFreeBondMarginal s d J' ω := by
  unfold fkFreeBondMarginal
  rw [fkFreeBondWeight_eq_two_pow_clusters, fkFreeBondWeight_eq_two_pow_clusters, mul_assoc]
  congr 1
  unfold fkBondWeight positiveFKRatio
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : ω e
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (posOpen (h e)).ne']
  · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

private theorem fkFreeAverage_coupling_mono_strict (s d : E → V) (J J' : E → ℝ)
    (hJ : ∀ e, 0 < J e) (hle : ∀ e, J e ≤ J' e)
    (f : (E → Bool) → ℝ) (hf : ∀ a, 0 ≤ f a) (hfM : Monotone f) :
    fkFreeAverage s d J f ≤ fkFreeAverage s d J' f := by
  have h' : ∀ e, 0 < J' e := fun e => (hJ e).trans_le (hle e)
  let R := positiveFKRatio J J'
  have h := fkFreeBondMarginal_fkg s d J (fun e => (hJ e).le) f R hf
    (positiveFKRatio_nonnegative J J' hJ h') hfM (positiveFKRatio_mono J J' hJ hle)
  simp_rw [show ∀ a, fkFreeBondMarginal s d J a * R a = fkFreeBondMarginal s d J' a from
    fkFreeBondMarginal_positiveRatio s d J J' hJ] at h
  have hterm (a : E → Bool) :
    fkFreeBondMarginal s d J a * (f a * R a) = fkFreeBondMarginal s d J' a * f a := by
    rw [mul_comm (f a) (R a), ← mul_assoc, fkFreeBondMarginal_positiveRatio s d J J' hJ]
  simp_rw [hterm] at h
  unfold fkFreeAverage
  exact (div_le_div_iff₀ (fkFreePartition_pos s d J (fun e => (hJ e).le))
    (fkFreePartition_pos s d J' (fun e => (h' e).le))).2 (by
      unfold fkFreePartition
      simpa only [mul_comm] using h)

private theorem fkFreeAverage_of_shift_tendsto (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : (E → Bool) → ℝ) :
    Tendsto (fun n : ℕ => fkFreeAverage s d (fun e => J e + ((n : ℝ)+1)⁻¹) f)
      atTop (𝓝 (fkFreeAverage s d J f)) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hWeight (a : E → Bool) : Tendsto
      (fun n : ℕ => fkFreeBondMarginal s d (fun e => J e + ((n : ℝ)+1)⁻¹) a)
      atTop (𝓝 (fkFreeBondMarginal s d J a)) := by
    unfold fkFreeBondMarginal
    simp_rw [fkFreeBondWeight_eq_two_pow_clusters]
    apply tendsto_const_nhds.mul
    unfold fkBondWeight
    refine tendsto_finsetProd _ fun e _ => ?_
    have hx : Tendsto (fun n : ℕ => Real.exp (-2*(J e+((n:ℝ)+1)⁻¹)))
        atTop (𝓝 (Real.exp (-2*J e))) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := J e)).add hinv |>.const_mul (-2))
    by_cases he : a e
    · simpa only [ite_eq_left he] using (tendsto_const_nhds (x := (1:ℝ))).sub hx
    · simpa only [ite_eq_right he] using hx
  unfold fkFreeAverage
  exact (tendsto_finsetSum _ fun a _ => (hWeight a).mul_const (f a)).div
    (tendsto_finsetSum _ fun a _ => hWeight a) (fkFreePartition_pos s d J hJ).ne'

theorem fkFreeAverage_coupling_mono (s d : E → V) (J J' : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hle : ∀ e, J e ≤ J' e)
    (f : (E → Bool) → ℝ) (hf : ∀ a, 0 ≤ f a) (hfM : Monotone f) :
    fkFreeAverage s d J f ≤ fkFreeAverage s d J' f := by
  apply le_of_tendsto_of_tendsto (fkFreeAverage_of_shift_tendsto s d J hJ f)
    (fkFreeAverage_of_shift_tendsto s d J' (fun e => (hJ e).trans (hle e)) f)
  exact Eventually.of_forall fun n => fkFreeAverage_coupling_mono_strict s d _ _
    (fun e => add_pos_of_nonneg_of_pos (hJ e) (by positivity))
    (fun e => by linarith [hle e]) f hf hfM

end TFIMCKG
