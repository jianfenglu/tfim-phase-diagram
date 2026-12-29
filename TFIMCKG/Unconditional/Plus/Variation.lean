module

public import TFIMCKG.OrderedMeshIsingFields

/-!
# Comparing a plus wall with a uniform longitudinal field

For positive finite laws the pointwise product of a probability difference
and the corresponding log probability difference is nonnegative. In the
Ising comparison this cancels the partition constants and all common bonds.
Time rotation then gives a cost of at most one coupling per wall label,
uniform in the Trotter mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Plus
open Filter
open scoped Topology

private theorem mean_le_of_log_sub {Ω : Type} [Fintype Ω]
    (p q F : Ω → ℝ) (a : ℝ) (hp : ∀ s, 0 < p s) (hq : ∀ s, 0 < q s)
    (hp' : ∑ s, p s = 1) (hq' : ∑ s, q s = 1)
    (hF : ∀ s, Real.log (q s) - Real.log (p s) = F s + a) :
    disorderedLawMean p F ≤ disorderedLawMean q F := by
  have he (s : Ω) : p s * (F s + a) ≤ q s * (F s + a) := by
    rw [← hF]
    rcases le_total (p s) (q s) with h|h
    · exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (Real.log_le_log (hp s) h))
    · exact mul_le_mul_of_nonpos_right h (sub_nonpos.mpr (Real.log_le_log (hq s) h))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ => he s)
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp', hq',
    add_le_add_iff_right, disorderedLawMean] using h

section Finite
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (J : E → ℝ)

private theorem mean_field (q : SpinConfig V → ℝ) (k : V → ℝ) :
    disorderedLawMean q (fun s => ∑ x, k x * spin (s x)) =
      ∑ x, k x * disorderedLawMean q (fun s => spin (s x)) := by
  simp only [disorderedLawMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

private theorem log_weight (h : V → ℝ) (s : SpinConfig V) :
    Real.log (disorderedSpinNormalized (disorderedIsingWeight src dst J h) s) =
      (∑ e, J e * spin (s (src e)) * spin (s (dst e))) + (∑ x, h x * spin (s x)) -
      Real.log (∑ t, disorderedIsingWeight src dst J h t) := by
  have hp := disorderedIsingWeight_pos src dst J h
  rw [disorderedSpinNormalized, Real.log_div (hp s).ne'
    (disorderedSpinNormalized_den_pos _ hp).ne']
  unfold disorderedIsingWeight fkSpinWeight
  rw [← Real.exp_sum, ← Real.exp_add, Real.log_exp]

/-- The change in the mean field energy is monotone in the field increment,
including when that increment has both signs. -/
theorem field_variation (h k : V → ℝ) :
    let m (B : V → ℝ) (x : V) := disorderedIsingMean src dst J B (fun s => spin (s x))
    (∑ x, k x * m h x) - (∑ x, h x * m h x) ≤
    (∑ x, k x * m k x) - (∑ x, h x * m k x) := by
  intro m
  let W := disorderedIsingWeight src dst J
  let F (s : SpinConfig V) := (∑ x, k x * spin (s x)) - (∑ x, h x * spin (s x))
  have hp := disorderedIsingWeight_pos src dst J h
  have hq := disorderedIsingWeight_pos src dst J k
  have hvar := mean_le_of_log_sub (disorderedSpinNormalized (W h)) (disorderedSpinNormalized (W k))
    F (Real.log (∑ t, W h t) - Real.log (∑ t, W k t))
    (disorderedSpinNormalized_pos _ hp) (disorderedSpinNormalized_pos _ hq)
    (disorderedSpinNormalized_law _ hp).2 (disorderedSpinNormalized_law _ hq).2 (by
      intro s
      unfold W F
      rw [log_weight, log_weight]
      ring)
  have he (q : SpinConfig V → ℝ) : disorderedLawMean q F =
      (∑ x, k x * disorderedLawMean q (fun s => spin (s x))) -
      (∑ x, h x * disorderedLawMean q (fun s => spin (s x))) := by
    rw [← mean_field, ← mean_field]
    simp only [F, disorderedLawMean, mul_sub, Finset.sum_sub_distrib]
  rw [he, he] at hvar
  exact hvar

end Finite

section Mesh
variable {V E H I : Type} [Fintype V] [Fintype E] [Fintype H] [Fintype I]
    (src dst : E → V) (J : E → ℝ)

/-- Weighted sum over labels, counting every incidence also at corners. -/
private theorem field_sum_mesh [DecidableEq V] (M : ℕ)
    (a : H → V) (B : H → ℝ) (g : ℝ) (c : I → V) (D : I → ℝ) :
    (∑ z, orderedMeshSiteField M c D z *
      disorderedIsingMean (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
        (orderedMeshSiteField M a B) (fun s => spin (s z))) =
    ∑ i, D i * orderedLocalGhostMeshMean M src dst a J B g (c i) 0 := by
  let m (z : GraphFKVertex V M) :=
    disorderedIsingMean (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
      (orderedMeshSiteField M a B) (fun s => spin (s z))
  have hm (i : I) (t : Fin (M+1)) : m (c i, t) =
      orderedLocalGhostMeshMean M src dst a J B g (c i) 0 :=
    (orderedLocalGhostMeshMean_as_Ising M src dst a J B g (c i) t).symm.trans
      (ghostTrotterConnection_eq_timeZero M src dst a J g B (c i) t)
  change (∑ z, orderedMeshSiteField M c D z * m z) = _
  unfold orderedMeshSiteField
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

private theorem comparison_mesh (M : ℕ) (c : H → V) {K v g : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : 0 ≤ K) (hv : 0 ≤ v) (hg : 0 < g) :
    v * (∑ x, orderedLocalGhostMeshMean M src dst c J (fun _ => K) g x 0) ≤
    v * (∑ x, orderedLocalGhostMeshMean M src dst id J (fun _ => v) g x 0) +
      Fintype.card H * K := by
  classical
  have h := field_variation (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
    (orderedMeshSiteField M c (fun _ => K)) (orderedMeshSiteField M id (fun _ => v))
  dsimp only at h
  rw [field_sum_mesh, field_sum_mesh, field_sum_mesh, field_sum_mesh] at h
  have h₁ : (∑ i, K * orderedLocalGhostMeshMean M src dst c J (fun _ => K) g (c i) 0) ≤
      Fintype.card H * K := by
    calc
      _ ≤ ∑ _i : H, K := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right hK
        (orderedLocalGhostMeshMean_mem_Icc M src dst c J _ g (c i) 0 hJ (fun _ => hK) hg).2
      _ = _ := by simp
  have h₂ : 0 ≤ ∑ i, K * orderedLocalGhostMeshMean M src dst id J (fun _ => v) g (c i) 0 :=
    Finset.sum_nonneg fun i _ => mul_nonneg hK
      (orderedLocalGhostMeshMean_mem_Icc M src dst id J _ g (c i) 0 hJ (fun _ => hv) hg).1
  simp only [id_eq] at h
  rw [Finset.mul_sum, Finset.mul_sum]
  linarith only [h, h₁, h₂]

/-- The total magnetization in a box with wall couplings K exceeds the
free-box value at field v by at most the wall cost divided by v for v > 0. -/
theorem comparison (c : H → V) {K v g : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : 0 ≤ K) (hv : 0 ≤ v) (hg : 0 < g) :
    v * (∑ x, orderedLocalGhostQuantumMean src dst c J (fun _ => K) g x) ≤
    v * (∑ x, orderedLocalGhostQuantumMean src dst id J (fun _ => v) g x) +
      Fintype.card H * K := by
  have h₁ := tendsto_finsetSum Finset.univ fun x _ =>
    orderedLocalGhostMeshMean_tendsto src dst c J (fun _ => K) g hg x (fun _ => 0)
  have h₂ := tendsto_finsetSum Finset.univ fun x _ =>
    orderedLocalGhostMeshMean_tendsto src dst id J (fun _ => v) g hg x (fun _ => 0)
  exact le_of_tendsto_of_tendsto' (h₁.const_mul v) ((h₂.const_mul v).add_const _)
    fun M => comparison_mesh src dst J M c hJ hK hv hg

end Mesh
end TFIMCKG.Plus
