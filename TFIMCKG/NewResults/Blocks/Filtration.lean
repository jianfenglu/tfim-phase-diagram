module

public import TFIMCKG.NewResults.Rods.HeatBath
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Exhausting physical rods by uniform time grids

For the variance argument in Appendix K.4.2 (L5666–5674), the sigma
algebra off a site must see the entire exterior trajectories. The meshes
with n! slots increase by refinement and contain every rational reading
eventually. Left regularity recovers the full real-time sigma algebra.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory Filter
open scoped Topology NNReal

/-- Parameter M of a periodic grid with exactly n! vertices per rod. -/
def rodGridIndex (n : ℕ) := n.factorial - 1

theorem rodGridIndex_succ (n : ℕ) : rodGridIndex n + 1 = n.factorial :=
  Nat.sub_add_cancel (Nat.factorial_pos n)

theorem tendsto_rodGridIndex : Tendsto rodGridIndex atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k+1, fun n hn => ?_⟩
  have := Nat.self_le_factorial n
  unfold rodGridIndex
  omega

theorem exists_rodGridSlot {i j n : ℕ} (h : i < j) (hd : j ∣ n.factorial) :
    ∃ t : Fin (rodGridIndex n+1),
      orderedWorldlineStepTime (rodGridIndex n) t = (i : ℝ) / j := by
  obtain ⟨k,hk⟩ := hd
  have hj : 0 < j := by omega
  have hk' : 0 < k := Nat.pos_of_ne_zero fun e => by
    have := Nat.factorial_pos n
    simp [e] at hk
    omega
  refine ⟨⟨i*k, by rw [rodGridIndex_succ, hk]; exact Nat.mul_lt_mul_of_pos_right h hk'⟩, ?_⟩
  simp only [orderedWorldlineStepTime, ← Nat.cast_add_one, rodGridIndex_succ, hk, Nat.cast_mul]
  field_simp

variable {Ω I : Type} [m : MeasurableSpace Ω] (P : Ω → I → ℝ → Bool)

@[instance_reducible] def rodGridSigma (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (orderedWorldlineRead P (rodGridIndex n)) inferInstance

omit m in
theorem rodGridSigma_mono : Monotone (rodGridSigma P) := by
  intro n k hnk
  let _ : MeasurableSpace Ω := rodGridSigma P k
  apply Measurable.comap_le
  refine Measurable.of_eval ?_
  rintro ⟨i,j⟩
  have hj := j.isLt.trans_eq (rodGridIndex_succ n)
  obtain ⟨t,ht⟩ := exists_rodGridSlot hj (Nat.factorial_dvd_factorial hnk)
  rw [← rodGridIndex_succ n, Nat.cast_add_one] at ht
  change Measurable[rodGridSigma P k] (fun w => P w i (orderedWorldlineStepTime _ j))
  simp only [orderedWorldlineStepTime] at ht ⊢
  rw [← ht]
  have hm : Measurable (orderedWorldlineRead P (rodGridIndex k)) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (i,t)).comp hm

theorem rodGridSigma_exhausts (hr : ∀ w i, OrderedWorldlineLeftRegular (P w i)) :
    orderedWorldlineRealSigma P ≤ ⨆ n, rodGridSigma P n := by
  rw [orderedWorldlineRealSigma_eq_rational P hr]
  let _ : MeasurableSpace Ω := ⨆ n, rodGridSigma P n
  apply Measurable.comap_le
  refine Measurable.of_eval ?_
  rintro ⟨i,q⟩
  have hq : (q.val : ℝ) < 1 := by exact_mod_cast q.property
  rw [NNRat.cast_def, div_lt_one (by exact_mod_cast q.val.den_pos)] at hq
  have hnum : q.val.num < q.val.den := by exact_mod_cast hq
  obtain ⟨t,ht⟩ := exists_rodGridSlot hnum (Nat.dvd_factorial q.val.den_pos le_rfl)
  change Measurable (fun w => P w i (q.val : ℝ))
  rw [NNRat.cast_def, ← ht]
  have hm : Measurable (orderedWorldlineRead P (rodGridIndex q.val.den)) :=
    Measurable.of_comap_le (le_iSup (rodGridSigma P) q.val.den)
  exact (measurable_pi_apply (i,t)).comp hm

def rodGridFiltration (hP : ∀ i t, Measurable (fun w => P w i t)) : Filtration ℕ m where
  seq := rodGridSigma P
  mono' := rodGridSigma_mono P
  le' n := (Measurable.of_eval (f := orderedWorldlineRead P (rodGridIndex n))
    fun z => hP z.1 _).comap_le

/-- Finite tests on the factorial grids approximate any bounded measurable
test, without enlarging the set of rods that it is allowed to read. -/
theorem exists_rodGridApprox (hP : ∀ i t, Measurable (fun w => P w i t))
    (hr : ∀ w i, OrderedWorldlineLeftRegular (P w i))
    (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Measurable[orderedWorldlineRealSigma P] f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ w, |f w| ≤ B) :
    ∃ F : (n : ℕ) → SpinConfig (GraphFKVertex I (rodGridIndex n)) → ℝ,
      (∀ n a, |F n a| ≤ B) ∧ ∀ᵐ w ∂ν, Tendsto (fun n =>
        F n (orderedWorldlineRead P (rodGridIndex n) w)) atTop (𝓝 (f w)) := by
  let A := rodGridFiltration P hP
  have hfa : Measurable[⨆ n, A n] f := hf.mono (rodGridSigma_exhausts P hr) le_rfl
  have hfm : Measurable f := hfa.mono (iSup_le fun n => A.le n) le_rfl
  have hi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable B
    (ae_of_all _ fun w => by simpa using hb w)
  have ht := hi.tendsto_ae_condExp (ℱ := A) hfa.stronglyMeasurable
  have hfn (n : ℕ) : Measurable[rodGridSigma P n] (ν[f | A n]) :=
    stronglyMeasurable_condExp.measurable
  choose G _ hG using fun n => (hfn n).exists_eq_measurable_comp
  refine ⟨fun n a => max (-B) (min B (G n a)), fun n a =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [ht] with w hw
  have eq : max (-B) (min B (f w)) = f w := by
    rw [min_eq_right (abs_le.mp (hb w)).2, max_eq_right (abs_le.mp (hb w)).1]
  conv_rhs => rw [← eq]
  simp_rw [hG] at hw
  exact tendsto_const_nhds.max (tendsto_const_nhds.min hw)

end TFIMCKG
