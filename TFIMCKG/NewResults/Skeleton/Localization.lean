module

public import TFIMCKG.NewResults.Skeleton.Missing
public import TFIMCKG.NewResults.Skeleton.Critical
public import TFIMCKG.NewResults.Aspect.Rotate

/-!
# Localization on the space-time torus

Appendix J.2.3, L4901–4904. The sum is over the entire charged
skeleton. The exceptional event allows the offending component
to depend on that realization.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {K g δ : ℝ} {w : ℕ}

theorem transverseSkeleton_missedCuts (hK : 0 ≤ K) (hg : 0 < g)
    (M : ℕ) (hw : 0 < w) (h : ℕ) :
    let D := Real.exp (-seamLoss K g 0 M w h)
    ∑ T, transverseSkeleton K g M w h T *
      (∑ P ∈ T, (missedCuts horizontalCut P : ℝ) / w) ≤ 2 * (1-D) / D := by
  exact skeletonMass_missedCuts (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (transverseSwap w h M) hw
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
    horizontalCut (signedRatio_horizontalCut K g M w h)

theorem transverseSkeleton_missedCuts_tail (hK : 0 ≤ K) (hg : 0 < g)
    (M : ℕ) (hw : 0 < w) (h : ℕ) (hδ : 0 < δ) :
    let D := Real.exp (-seamLoss K g 0 M w h)
    orderedMeasuredEventMass (transverseSkeleton K g M w h)
      (fun T => ∃ P ∈ T, δ ≤ (missedCuts horizontalCut P : ℝ) / w) ≤
      2 * (1-D) / D / δ := by
  exact skeletonMass_missedCuts_tail (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (transverseSwap w h M) hw
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
    horizontalCut (signedRatio_horizontalCut K g M w h) hδ

section Pair
variable {X : Type} [Fintype X] (μ : X → ℝ)

theorem orderedMeasuredEventMass_pair (A B : X → Prop) :
    orderedMeasuredEventMass (fun t : X × X => μ t.1 * μ t.2) (fun t => A t.1 ∧ B t.2) =
      orderedMeasuredEventMass μ A * orderedMeasuredEventMass μ B := by
  unfold orderedMeasuredEventMass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : A a <;> by_cases hb : B b <;> simp [ha,hb]

theorem orderedMeasuredEventMass_pair_union (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (A : X → Prop) :
    orderedMeasuredEventMass (fun t : X × X => μ t.1 * μ t.2) (fun t => A t.1 ∨ A t.2) ≤
      2 * orderedMeasuredEventMass μ A := by
  rw [two_mul]
  have hu : orderedMeasuredEventMass μ (fun _ => True) = 1 := by
    simp [orderedMeasuredEventMass,hm]
  have he := orderedMeasuredEventMass_pair μ A (fun _ => True)
  have hf := orderedMeasuredEventMass_pair μ (fun _ => True) A
  simp only [hu,mul_one,one_mul,and_true,true_and] at he hf
  rw [← he]
  conv_rhs => rhs; rw [he,← hf]
  rw [orderedMeasuredEventMass,orderedMeasuredEventMass,orderedMeasuredEventMass,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have hn := mul_nonneg (hμ t.1) (hμ t.2)
  by_cases ha : A t.1 <;> by_cases hb : A t.2 <;> simp [ha,hb,hn]

theorem orderedMeasuredCondMass_pair_union (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (A B : X → Prop) {q : ℝ} (hq : 0 < q) (hb : q ≤ (orderedMeasuredEventMass μ B)^2) :
    orderedMeasuredCondMass (fun t : X × X => μ t.1 * μ t.2) (fun t => B t.1 ∧ B t.2)
      (fun t => A t.1 ∨ A t.2) ≤ 2 * orderedMeasuredEventMass μ A / q := by
  rw [orderedMeasuredCondMass,orderedMeasuredEventMass_pair,← sq]
  refine div_le_div₀ (mul_nonneg (by norm_num) (orderedMeasuredEventMass_nonneg μ hμ _)) ?_ hq hb
  refine le_trans ?_ (orderedMeasuredEventMass_pair_union μ hμ hm A)
  refine orderedMeasuredEventMass_mono _ ?_ ?_
  · exact fun t => mul_nonneg (hμ t.1) (hμ t.2)
  · exact fun _ h => h.1

end Pair

/-- A single threshold for the fractional error and the one-draw failure
probability. The reciprocal keeps the threshold positive even for D = 1. -/
@[expose] def seamTolerance (D : ℝ) (h : ℕ) : ℝ :=
  Real.sqrt (2 * (1-D) / D) + 1 / ((h:ℝ) + 1)

theorem seamTolerance_pos (D : ℝ) (h : ℕ) : 0 < seamTolerance D h := by
  unfold seamTolerance
  positivity

open Filter Topology in
theorem tendsto_seamTolerance {D : ℕ → ℝ} (hD : Tendsto D atTop (𝓝 1)) :
    Tendsto (fun h => seamTolerance (D h) h) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun h => Real.sqrt (2 * (1-D h) / D h)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hD)).div hD one_ne_zero).sqrt
  have h₂ : Tendsto (fun h : ℕ => 1 / ((h:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop)
  simpa [seamTolerance] using h₁.add h₂

theorem transverseSkeleton_localization (hK : 0 ≤ K) (hg : 0 < g)
    (M : ℕ) (hw : 0 < w) (h : ℕ) {q : ℝ} (hq : 0 < q) (b : ℕ) :
    letI : Fintype (Finset (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool)) :=
      inferInstance
    let μ := transverseSkeleton K g M w h
    let B := fun T => b ≤ Finset.card T ∧ Finset.card T ≤ 2*b
    let D := Real.exp (-seamLoss K g 0 M w h)
    let ε := seamTolerance D h
    let A := fun T => ∃ P ∈ T, ε ≤ (missedCuts horizontalCut P : ℝ) / w
    q ≤ (orderedMeasuredEventMass μ B)^2 →
      orderedMeasuredEventMass μ A ≤ ε ∧
      orderedMeasuredEventMass (fun t : _ × _ => μ t.1 * μ t.2) (fun t => A t.1 ∨ A t.2) ≤ 2*ε ∧
      orderedMeasuredCondMass (fun t : _ × _ => μ t.1 * μ t.2) (fun t => B t.1 ∧ B t.2)
        (fun t => A t.1 ∨ A t.2) ≤ 2*ε/q := by
  intro μ B D ε A hb
  obtain ⟨h₀,h₁,-,-⟩ := transverseSkeleton_probability hK hg M w h
  have hε := seamTolerance_pos D h
  have he : orderedMeasuredEventMass μ A ≤ ε := by
    refine (transverseSkeleton_missedCuts_tail hK hg M hw h hε).trans ?_
    rw [div_le_iff₀ hε,← sq]
    unfold ε seamTolerance
    refine le_trans ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) _)
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  have hp := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)
  exact ⟨he,(orderedMeasuredEventMass_pair_union μ h₀ h₁ A).trans hp,
    (orderedMeasuredCondMass_pair_union μ h₀ h₁ A B hq hb).trans
      (div_le_div_of_nonneg_right hp hq.le)⟩

end TFIMCKG
