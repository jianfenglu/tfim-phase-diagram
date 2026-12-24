module

public import TFIMCKG.NewResults.Thermal.Cylinder
import TFIMCKG.NewResults.Transfer.Extend
import TFIMCKG.NewResults.Mask.Compatible
import TFIMCKG.OrderedFKExposedFaceTrial

/-!
# Straight winding on a free cylinder

Appendix J.3.6, p. 126, L5063. Keep all time bonds on a single column
of rods and one spatial bridge at each height. A compatible labeling
would be constant on the column, yet change across its closing seam.
The corridor estimate pays a positive rate independent of the time mesh.
-/

public section
namespace TFIMCKG
open Filter
open scoped Classical

variable {K g : ℝ} {w h M : ℕ}

/-- A full column with bridges between consecutive rods forces a winding.
The times of the bridges need not coincide. -/
private theorem straight_winding_incompatible (hh : 1 ≤ h)
    (ω : GraphFKEdge (CylinderVertex 1 h) (CylinderEdge 1 h) M → Bool)
    (hc : ∀ v, orderedMeshClearColumn ω v)
    (hb : ∀ v, ∃ t, ω (.inl (.inr v, t)) = true) :
    ¬ ∃ x, fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap 1 h M) ω x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rintro ⟨x, hx⟩
  have ht (v : CylinderVertex 1 (n+1)) (t : Fin (M+1)) : x (v, t) = x (v, 0) := by
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      have he := hx (.inr (v, t.castSucc)) (hc v _)
      change x (v, t.castSucc) = (x (v, t.castSucc + 1) ^^ false) at he
      rw [Bool.xor_false, Fin.coeSucc_eq_succ] at he
      exact he.symm.trans ih
  let y (j : Fin (n+1)) := x ((0, j), 0)
  have step (j : Fin (n+1)) : y j = (y (finRotate (n+1) j) ^^ decide (j.val + 1 = n+1)) := by
    obtain ⟨t, he⟩ := hb (0, j)
    have hs := hx (.inl (.inr (0, j), t)) he
    change x ((0, j), t) = (x ((0, finRotate (n+1) j), t) ^^ decide (j.val + 1 = n+1)) at hs
    rw [ht _ t, ht _ t] at hs
    exact hs
  have hy (j : Fin (n+1)) : y j = y 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj := step j.castSucc
      have hs : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      have hn : j.val + 1 ≠ n+1 := by omega
      rw [hs, Fin.val_castSucc, decide_eq_false hn, Bool.xor_false] at hj
      exact hj.symm.trans ih
  have hlast := step (Fin.last n)
  rw [hy, finRotate_last, Fin.val_last, decide_eq_true rfl] at hlast
  cases h0 : y 0 <;> simp [h0] at hlast

private theorem corridor_rate_le_twist {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) (J : E → ℝ) (hJ : 0 ≤ J) (hg : 0 < g) (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) (p : GraphFKEdge V E M → Bool)
    (h : ∀ ω, orderedMeshCorridorSuccess S F I ω →
      ¬ ∃ x, fkTwistCompatible (graphFKSrc s) (graphFKDst d) p ω x) :
    orderedMeshCorridorRate M S F I J g ≤ 1 -
      Real.exp (fieldLogZ (graphFKSrc s) (graphFKDst d) (sheetSign p * graphFKCoupling M J g) 0 -
        fieldLogZ (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) 0) := by
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  have hH : 0 ≤ H := graphFKCoupling_nonneg M J g hg hJ
  have hZ := fkFreePartition_pos (graphFKSrc s) (graphFKDst d) H hH
  have htrial := orderedMeshCorridor_success_trial M s d J g hJ hg S F I (fun _ => True)
    (fun _ _ _ _ => Iff.rfl)
  rw [exp_fieldLogZ_twist_sub_eq_fkFreeAverage, fkFreeAverage, one_sub_div hZ.ne', le_div_iff₀ hZ]
  simp only [orderedFKEventMass, ite_true, true_and] at htrial
  refine htrial.trans ?_
  rw [fkFreePartition, ← Finset.sum_sub_distrib]
  unfold H
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : orderedMeshCorridorSuccess S F I ω
  · simp only [hs, ite_true, h ω hs, ite_false, mul_zero, sub_zero, le_rfl]
  · have hn := fkFreeBondMarginal_nonneg (graphFKSrc s) (graphFKDst d) H hH ω
    by_cases ha : ∃ x, fkTwistCompatible (graphFKSrc s) (graphFKDst d) p ω x
    · simp only [hs, ite_false, ha, ite_true, mul_one, sub_self, le_rfl]
    · simpa only [hs, ha, ite_false, mul_zero, sub_zero] using hn

private theorem free_winding_one_lower (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h) (M : ℕ) :
    Real.exp (-2 * g * h) * (1 - Real.exp (-K)) ^ h ≤ 1 - Real.exp (-seamLoss K g 0 M 1 h) := by
  let f : CylinderVertex 1 h ↪ CylinderEdge 1 h := ⟨Sum.inr, Sum.inr_injective⟩
  let F := Finset.univ.map f
  let I : CylinderEdge 1 h → Finset (Fin (M+1)) := fun _ => Finset.univ
  have hr : orderedMeshCorridorRate M (Finset.univ : Finset (CylinderVertex 1 h)) F I
      (cylinderCoupling K 0 K) g = Real.exp (-2 * g * h) * (1 - Real.exp (-K)) ^ h := by
    have hn : 0 < (M : ℝ) + 1 := by positivity
    simp [orderedMeshCorridorRate, F, f, I, Finset.prod_map, cylinderCoupling, axialCoupling,
      CylinderVertex, div_self hn.ne']
  rw [← hr, seamLoss, neg_sub, cylinderLogZ, cylinderLogZ, ← transverseSwap_coupling]
  refine corridor_rate_le_twist cylinderSrc cylinderDst _ (cylinderCoupling_nonneg hK le_rfl hK)
    hg _ _ _ _ fun ω hs => straight_winding_incompatible hh ω
      (fun v => hs.1 v (Finset.mem_univ v)) ?_
  intro v
  obtain ⟨t, _, ht⟩ := hs.2 (f v) (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  exact ⟨t, ht⟩

/-- Widening a free cylinder preserves the straight winding lower bound at every mesh. -/
theorem free_winding_lower (hK : 0 ≤ K) (hg : 0 < g) (hw : 1 ≤ w) (hh : 1 ≤ h) (M : ℕ) :
    Real.exp (-2 * g * h) * (1 - Real.exp (-K)) ^ h ≤ 1 - Real.exp (-seamLoss K g 0 M w h) :=
  (free_winding_one_lower hK hg hh M).trans
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (seamLoss_free_mono hK hg M h hw))) _)

/-- The same quantitative winding probability survives the physical limit. -/
theorem thermal_free_winding_lower (hK : 0 ≤ K) (hg : 0 < g) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    Real.exp (-2 * g * h) * (1 - Real.exp (-K)) ^ h ≤
      1 - Real.exp (-thermalSeamLoss K g 0 w h) :=
  ge_of_tendsto' ((seamLoss_tendsto K g 0 hg w h).neg.rexp.const_sub 1)
    (free_winding_lower hK hg hw hh)

/-- A single occupied winding has strictly positive probability even at width one. -/
theorem thermal_free_winding_pos (hK : 0 < K) (hg : 0 < g) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    0 < 1 - Real.exp (-thermalSeamLoss K g 0 w h) :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _)
    (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hK))) _))
    (thermal_free_winding_lower hK.le hg hw hh)

/-- One constant handles all bounded exceptional heights, all positive widths and all meshes. -/
theorem exists_free_winding_lower_of_height_le (hK : 0 < K) (hg : 0 < g) (H : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w h : ℕ, 1 ≤ w → 1 ≤ h → h ≤ H →
      (∀ M : ℕ, c ≤ 1 - Real.exp (-seamLoss K g 0 M w h)) ∧
      c ≤ 1 - Real.exp (-thermalSeamLoss K g 0 w h) := by
  have ht : 0 < 1 - Real.exp (-K) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hK))
  refine ⟨Real.exp (-2 * g * H) * (1 - Real.exp (-K)) ^ H,
    mul_pos (Real.exp_pos _) (pow_pos ht _), fun w h hw hh hH => ?_⟩
  have hl := mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hH)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) hg.le)))
    (pow_le_pow_of_le_one ht.le (sub_le_self _ (Real.exp_pos _).le) hH)
    (pow_pos ht H).le (Real.exp_pos _).le
  exact ⟨fun M => hl.trans (free_winding_lower hK.le hg hw hh M),
    hl.trans (thermal_free_winding_lower hK.le hg hw hh)⟩

end TFIMCKG
