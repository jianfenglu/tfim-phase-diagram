module

public import TFIMCKG.NewResults.Contacts.Many
public import TFIMCKG.NewResults.Skeleton.Sequence

/-!
# Joint probability of the listed data

Appendix J.3.1, L4964–4978. Remove the two exceptional events in
the product skeleton law before averaging over the uniform shift.
No conditional independence of the two exceptional events is used.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

theorem orderedMeasuredEventMass_after_errors {X Z : Type} [Fintype X] [Fintype Z]
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {A B C : X → Prop} {G : Z → X → Prop} {q : ℝ}
    (hA : q ≤ orderedMeasuredEventMass μ A)
    (hB : orderedMeasuredEventMass μ B ≤ q/4)
    (hC : orderedMeasuredEventMass μ C ≤ q/4)
    (hG : ∀ x, μ x ≠ 0 → A x → ¬ B x → ¬ C x → 1/2000000 ≤ exceptionFraction G x) :
    q/4000000 ≤ (∑ z, orderedMeasuredEventMass μ (G z)) / Fintype.card Z := by
  rw [← exceptionFraction_mean]
  have he : orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ B + orderedMeasuredEventMass μ C +
        2000000 * ∑ x, μ x * exceptionFraction G x := by
    unfold orderedMeasuredEventMass
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hw := hμ x
    have ht : 0 ≤ μ x * exceptionFraction G x := mul_nonneg hw (by unfold exceptionFraction; positivity)
    by_cases ha : A x
    · by_cases hb : B x
      · rw [ite_eq_left ha,ite_eq_left hb]
        split <;> linarith only [ht,hw]
      by_cases hc : C x
      · rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left hc]
        linarith only [ht]
      rw [ite_eq_left ha,ite_eq_right hb,ite_eq_right hc]
      by_cases hx : μ x = 0
      · simp [hx]
      linarith only [mul_le_mul_of_nonneg_left (hG x hx ha hb hc) hw]
    rw [ite_eq_right ha]
    split <;> split <;> linarith only [ht,hw]
  linarith only [he,hA,hB,hC]

variable {w h M k m : ℕ} [NeZero w] [NeZero h] {K g B Δ ε q δ : ℝ}

def goodShiftMass (K g : ℝ) (m k : ℕ) (B Δ ε : ℝ) (f : PairRodRule w h M) : ℝ :=
  letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
  (∑ z, orderedMeasuredEventMass (iidMass (transverseSkeleton K g M w h))
    (goodShift m k B Δ ε f z)) / Fintype.card (Bool × Fin w)

theorem goodShiftMass_lower (hK : 0 ≤ K) (hg : 0 < g)
    {f : PairRodRule w h M} (hf : ChoosesContact f)
    (hm : 0 < m) (hk : 1 < k) (hm' : (m:ℝ) ≤ Real.exp (B*k))
    (hc : 4000000 * Real.exp (B*k) * (4*ε + 4/w) ≤ 2)
    (hδ : δ ≤ 1/2000000) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    q ≤ (orderedMeasuredEventMass μ (inSizeBin m))^2 →
    orderedMeasuredEventMass (iidMass μ)
      (fun t => missesTooMany ε t.1 ∨ missesTooMany ε t.2) ≤ q/4 →
    orderedMeasuredEventMass (iidMass μ) (fun t =>
      δ < exceptionFraction (shiftLoadException Δ (selectPairRods f)) t) ≤ q/4 →
    q/4000000 ≤ goodShiftMass K g m k B Δ ε f := by
  intro μ hq hb hl
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  have hw := (transverseSkeleton_probability hK hg M w h).1
  rw [sq,← orderedMeasuredEventMass_pair] at hq
  exact orderedMeasuredEventMass_after_errors (μ := iidMass μ)
    (fun t => mul_nonneg (hw t.1) (hw t.2)) hq hb hl (G := goodShift m k B Δ ε f)
    fun _ hp ha he hs => many_goodShifts hf hp hm hk hm' ha he hc ((le_of_not_gt hs).trans hδ)

end TFIMCKG
