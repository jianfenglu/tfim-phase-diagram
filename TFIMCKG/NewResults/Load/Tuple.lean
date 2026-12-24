module

public import TFIMCKG.NewResults.Load.Fresh
public import TFIMCKG.NewResults.Load.Visitors
import TFIMCKG.NewResults.Slab.Cut

/-!
# Visits after selecting components in two independent draws

Appendix J.2.4, L4912–4914. The two sets of named shapes and both
rods are fixed before revealing the remaining shapes. Choosing the
second rod by an inverse spatial shift is a special case.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {w h M : ℕ} {K g : ℝ}

theorem transverseSkeleton_tuple_tail (hK : 0 ≤ K) (hg : 0 < g)
    (F G : Finset (CylinderShape w h M)) (x y : CylinderVertex w h) (r : ℕ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    orderedMeasuredEventMass (iidMass μ) (fun t => containsTuple F G t ∧
      r ≤ rodVisitors x (t.1 \ F) + rodVisitors y (t.2 \ G)) ≤
      orderedMeasuredEventMass (iidMass μ) (containsTuple F G) *
        ((16*K)^r / (r.factorial : ℝ)) := by
  intro μ
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  let J := graphFKCoupling (V := CylinderVertex w h) M (cylinderCoupling (w := w) (h := h) K K K) g
  let J' (T) := simonInsideWeight s d (shapeFree s d T) J
  have hj : 0 ≤ J := graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK)
  have h₀ (T) : 0 ≤ J' T := simonInsideWeight_nonneg s d _ hj
  have h₁ (T) : J' T ≤ J := simonInsideWeight_le s d _ hj
  have hf (T) : FreshResidual μ T (meshSkeleton w h M (J' T)) :=
    skeletonMass_freshResidual s d J (transverseSwap w h M) T
  exact (hf F).pair_tail (hf G) (skeletonMass_nonneg _ _ _ _ hj)
    (fun t => rodVisitors x t.1 + rodVisitors y t.2) r
      (meshSkeleton_pair_rodVisitors hK (h₀ F) (h₀ G) (h₁ F) (h₁ G) x y r)

theorem transverseSkeleton_tuple_conditional (hK : 0 ≤ K) (hg : 0 < g)
    (F G : Finset (CylinderShape w h M)) (x y : CylinderVertex w h) (r : ℕ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    0 < orderedMeasuredEventMass (iidMass μ) (containsTuple F G) →
    orderedMeasuredCondMass (iidMass μ) (containsTuple F G)
      (fun t => r ≤ rodVisitors x (t.1 \ F) + rodVisitors y (t.2 \ G)) ≤
        (16*K)^r / (r.factorial : ℝ) := by
  intro μ hpos
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  rw [orderedMeasuredCondMass,div_le_iff₀ hpos,mul_comm]
  refine le_trans (le_of_eq ?_) (transverseSkeleton_tuple_tail hK hg F G x y r)
  exact congrArg (orderedMeasuredEventMass _) (funext fun _ => propext and_comm)

theorem rodVisitors_le_add_sdiff (F T : Finset (CylinderShape w h M)) (x : CylinderVertex w h) :
    rodVisitors x T ≤ F.card + rodVisitors x (T \ F) := by
  unfold rodVisitors
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro P hP
  obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hP
  by_cases h : P ∈ F
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,h⟩,hx⟩)

theorem transverseSkeleton_tuple_load (hK : 0 ≤ K) (hg : 0 < g)
    (F G : Finset (CylinderShape w h M)) (x y : CylinderVertex w h)
    (hc : F.card + G.card ≤ 4) {r : ℕ} {Δ : ℝ} (hΔ : 4 + (r:ℝ) ≤ Δ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    orderedMeasuredEventMass (iidMass μ) (fun t => containsTuple F G t ∧
      Δ < (rodVisitors x t.1 + rodVisitors y t.2 : ℕ)) ≤
      orderedMeasuredEventMass (iidMass μ) (containsTuple F G) *
        ((16*K)^r / (r.factorial : ℝ)) := by
  intro μ
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  have hm := (transverseSkeleton_probability hK hg M w h).1
  refine le_trans ?_ (transverseSkeleton_tuple_tail hK hg F G x y r)
  refine orderedMeasuredEventMass_mono (iidMass μ) ?_ ?_
  · exact fun t => mul_nonneg (hm t.1) (hm t.2)
  intro t ht
  have h : 4 + r < rodVisitors x t.1 + rodVisitors y t.2 := by exact_mod_cast hΔ.trans_lt ht.2
  have hx := rodVisitors_le_add_sdiff F t.1 x
  have hy := rodVisitors_le_add_sdiff G t.2 y
  exact ⟨ht.1,by omega⟩

end TFIMCKG
