module

public import TFIMCKG.NewResults.Rods.FourCycle
public import TFIMCKG.NewResults.Rods.Complex
public import TFIMCKG.ClassicalDirichlet

/-! The finite four-point fibers in L.2.7, L5877–5880.
Each pair of endpoint configurations is counted four times in the sum
over all configurations and replacements at a fixed site. -/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory

variable {L : ℕ}

/-- Replace both spins at i, preserving every other endpoint. -/
def pairResample (i : Site L) (y x : SpinConfig (Site L)) (a : Bool × Bool) :=
  (Function.update y i a.1, Function.update x i a.2)

/-- Conditional mean on the four choices at i, using unnormalized masses. -/
def pairFiberMean (i : Site L) (w : SpinConfig (Site L) → SpinConfig (Site L) → ℝ)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) (y x : SpinConfig (Site L)) : ℂ :=
  let p := pairResample i y x
  (∑ a, (w (p a).1 (p a).2 : ℂ) * f (p a).1 (p a).2) /
    ((∑ a, w (p a).1 (p a).2 : ℝ) : ℂ)

theorem pairFiberMean_update (i : Site L) (w : SpinConfig (Site L) → SpinConfig (Site L) → ℝ)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) (y x : SpinConfig (Site L))
    (a : Bool × Bool) :
    pairFiberMean i w f (pairResample i y x a).1 (pairResample i y x a).2 =
      pairFiberMean i w f y x := by
  simp only [pairFiberMean, pairResample, Function.update_idem]

private theorem pair_update_sum (i : Site L) (f : SpinConfig (Site L) → ℝ) :
    ∑ x, ∑ a, f (Function.update x i a) = 2 * ∑ x, f x := by
  have he (x : SpinConfig (Site L)) :
      ∑ a, f (Function.update x i a) = f x + f (flip i x) := by
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    rw [Fintype.sum_bool, flip]
    cases h : x i <;> rw [h] at hx <;> simp [hx, add_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib, classical_flip_sum, two_mul]

theorem pairResample_sum (i : Site L) (f : SpinConfig (Site L) → SpinConfig (Site L) → ℝ) :
    ∑ y, ∑ x, ∑ a, f (pairResample i y x a).1 (pairResample i y x a).2 =
      4 * ∑ y, ∑ x, f y x := by
  simp only [pairResample, Fintype.sum_prod_type]
  have he (y : SpinConfig (Site L)) :
      ∑ x, ∑ a, ∑ b, f (Function.update y i a) (Function.update x i b) =
        2 * ∑ a, ∑ x, f (Function.update y i a) x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => pair_update_sum i (f (Function.update y i a))
  simp_rw [he]
  rw [← Finset.mul_sum, pair_update_sum i (fun y => ∑ x, f y x)]
  ring

/-- Sum the four-cycle estimate over the other endpoint spins. The
constant counts both directions of each flip in the right side. -/
theorem pairFiberMean_flip_bound (i : Site L)
    (w : SpinConfig (Site L) → SpinConfig (Site L) → ℝ)
    (hw : ∀ y x, 0 < w y x) {C : ℝ}
    (hc : ∀ y' x' y x : SpinConfig (Site L),
      (∀ j, j ≠ i → y' j = y j) → (∀ j, j ≠ i → x' j = x j) → w y' x' ≤ C * w y x)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) :
    ∑ y, ∑ x, w y x * ‖f y x - pairFiberMean i w f y x‖^2 ≤
      C/4 * ∑ y, ∑ x, w y x *
        (‖f y x - f (flip i y) x‖^2 + ‖f y x - f y (flip i x)‖^2) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  rw [mul_left_comm 4 (C / 4), ← pairResample_sum i, ← pairResample_sum i]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
  let p := pairResample i y x
  let W (a : Bool × Bool) := w (p a).1 (p a).2
  let F (a : Bool × Bool) := f (p a).1 (p a).2
  have hratio (a b : Bool × Bool) : W a ≤ C * W b := by
    apply hc <;> intro j hj <;> simp [p, pairResample, Function.update_of_ne hj]
  have h := four_cycle_variance_le W (fun _ => hw _ _) hratio F
  simp only [pairFiberMean_update]
  simp only [pairResample, flip, Function.update_self, Function.update_idem]
  simpa only [W, F, p, pairResample, pairFiberMean, Finset.mul_sum] using h

/-- Spin configuration read simultaneously at a single time. -/
def rodSnapshot (t : OrderedUnitWorldlineTime)
    (ω : OrderedUnitRodArray (Site L)) : SpinConfig (Site L) := fun i => ω (i,t)

theorem measurable_rodSnapshot (t : OrderedUnitWorldlineTime) :
    Measurable (rodSnapshot (L := L) t) :=
  Measurable.of_eval fun i => measurable_pi_apply (i,t)

theorem measurable_rodSnapshot_update (i : Site L) (t : OrderedUnitWorldlineTime) (a : Bool) :
    Measurable[rodExterior i] (fun ω => Function.update (rodSnapshot t ω) i a) := by
  let r : OrderedUnitRodArray (Site L) → OrderedUnitRodArray {j : Site L // j ≠ i} :=
    fun ω z => ω (z.1.val, z.2)
  have hr : Measurable[rodExterior i] r := comap_measurable r
  let _ : MeasurableSpace (OrderedUnitRodArray (Site L)) := rodExterior i
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply (⟨j,hj⟩,t)).comp hr

theorem measurable_pair_test {Ω : Type*} [MeasurableSpace Ω]
    {x y : Ω → SpinConfig (Site L)} (hx : Measurable x) (hy : Measurable y)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) :
    Measurable fun ω => f (x ω) (y ω) := by
  have hm : Measurable (Function.uncurry f) := measurable_of_countable _
  exact hm.comp (hx.prodMk hy)

theorem measurable_pairFiberMean (i : Site L) (t u : OrderedUnitWorldlineTime)
    (w : SpinConfig (Site L) → SpinConfig (Site L) → ℝ)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) :
    Measurable[rodExterior i] (fun ω =>
      pairFiberMean i w f (rodSnapshot t ω) (rodSnapshot u ω)) := by
  have he : (fun ω => pairFiberMean i w f (rodSnapshot t ω) (rodSnapshot u ω)) =
      (fun ω => pairFiberMean i w f (Function.update (rodSnapshot t ω) i false)
        (Function.update (rodSnapshot u ω) i false)) :=
    funext fun ω => (pairFiberMean_update i w f _ _ (false,false)).symm
  rw [he]
  let _ : MeasurableSpace (OrderedUnitRodArray (Site L)) := rodExterior i
  exact measurable_pair_test (measurable_rodSnapshot_update i t false)
    (measurable_rodSnapshot_update i u false) (pairFiberMean i w f)

theorem bounded_snapshot_test (t u : OrderedUnitWorldlineTime)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) :
    ∃ B : ℝ, ∀ ω, ‖f (rodSnapshot t ω) (rodSnapshot u ω)‖ ≤ B := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : SpinConfig (Site L) × SpinConfig (Site L) => ‖f p.1 p.2‖) Finset.univ_nonempty
  exact ⟨_, fun ω => hp (rodSnapshot t ω, rodSnapshot u ω) (Finset.mem_univ _)⟩

end TFIMCKG
