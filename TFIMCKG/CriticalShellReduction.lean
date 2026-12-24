module

public import TFIMCKG.FiniteFKAssociation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Analytic and finite-FK parts of the critical shell argument.
The continuum Simon–Lieb and susceptibility hypotheses are kept explicit. -/

@[expose] public noncomputable section

namespace TFIMCKG

open Filter MeasureTheory
open scoped Topology BigOperators Interval Classical

/-- A Simon–Lieb exit recursion with coefficient below one would bound
the susceptibility uniformly over all sufficiently large tori. -/
theorem critical_exit_coefficient_ge_one (χ : ℕ → ℝ) (A q : ℝ)
    (hdiv : Tendsto χ atTop atTop)
    (hrec : ∀ᶠ L in atTop, χ L ≤ A + q * χ L) :
    1 ≤ q := by
  by_contra! hn
  have hd : 0 < 1 - q := sub_pos.mpr hn
  have hlarge : ∀ᶠ L in atTop, A / (1 - q) < χ L :=
    (tendsto_atTop.1 hdiv (A / (1 - q) + 1)).mono fun _ h => by linarith
  have hf : ∀ᶠ _ in (atTop : Filter ℕ), False := by
    filter_upwards [hrec, hlarge] with L h₁ h₂
    have hc := (div_lt_iff₀ hd).mp h₂
    nlinarith
  obtain ⟨_, hh⟩ := hf.exists
  exact hh

/-- A nontrivial exit sum gives one boundary-edge endpoint carrying an
inverse-boundary-cardinality amount of integrated correlation. -/
theorem critical_exit_sum_has_large_edge {E : Type*} [DecidableEq E]
    (S : Finset E) (c : E → ℝ) {K H : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hcard : (S.card : ℝ) ≤ H)
    (hexit : 1 ≤ K * ∑ e ∈ S, c e) :
    ∃ e ∈ S, 1 / (K * H) ≤ c e := by
  by_contra! h
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    norm_num [he] at hexit
  have hs := Finset.sum_lt_sum_of_nonempty hne (fun e he => h e he)
  have hh : K * (∑ e ∈ S, c e) < K * ((S.card : ℝ) * (1 / (K * H))) := by
    apply mul_lt_mul_of_pos_left _ hK
    simpa only [Finset.sum_const, nsmul_eq_mul] using hs
  have hden : 0 < K * H := mul_pos hK hH
  have hbound : K * ((S.card : ℝ) * (1 / (K * H))) ≤ 1 := by
    calc
      _ ≤ K * (H * (1 / (K * H))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hK.le
      _ = _ := by field_simp
  exact (not_lt_of_ge hexit) (hh.trans_le hbound)

/-- An integrated signal on unit time produces a genuine time point;
losing a factor two makes this valid without continuity. -/
theorem critical_unit_time_large_value (c : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hi : IntervalIntegrable c volume 0 1) (hs : δ ≤ ∫ t in (0:ℝ)..1, c t) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, δ / 2 ≤ c t := by
  by_contra! h
  have hle : (∫ t in (0:ℝ)..1, c t) ≤ ∫ _t in (0:ℝ)..1, δ / 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num) hi (by simp)
    intro t ht
    exact (h t ht).le
  norm_num at hle
  linarith

/-- Multiplication of the finite spatial signal and the no-death event
for the actual FK law. This is the finite step of the equal-time signal
argument rather than an assumed two-point comparison. -/
theorem critical_fk_equalTime_signal {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (u v w : V) (P : (E → Bool) → Prop)
    (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b)
    (hconn : ∀ a, P a → fkIntrinsicConnected src dst a v w)
    {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hspace : δ ≤ fkFreeAverage src dst J
      (fun a => if fkIntrinsicConnected src dst a u v then 1 else 0))
    (htime : p ≤ fkFreeAverage src dst J (fun a => if P a then 1 else 0)) :
    δ * p ≤ fkFreeAverage src dst J
      (fun a => if fkIntrinsicConnected src dst a u w then 1 else 0) := by
  classical
  exact (mul_le_mul hspace htime hp (hδ.trans hspace)).trans
    (fkFreeAverage_connection_glue src dst J hJ u v w P hP hconn)

end TFIMCKG
