module
public import TFIMCKG.Unconditional.Slope.Tilt
public import TFIMCKG.DisorderedBGDomain
public import TFIMCKG.DisorderedSimonSusceptibilityShell

/-! On a fixed spatial volume, the mesh field couples to the sum of the
time-averaged spins. Its product with the marked spin has zero-field mean
equal to the FK mesh susceptibility, with the same normalization. -/
@[expose] public noncomputable section
namespace TFIMCKG.Slope
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def meshTotal (M : ℕ) (σ : SpinConfig (GraphFKVertex V M)) : ℝ :=
  ((M:ℝ)+1)⁻¹ * ∑ z, spin (σ z)

omit [DecidableEq V] in
theorem meshTotal_abs (M : ℕ) (σ : SpinConfig (GraphFKVertex V M)) :
    |meshTotal M σ| ≤ (Fintype.card V : ℝ) := by
  unfold meshTotal
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((M:ℝ)+1)⁻¹)]
  have hb (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem uniform_field (M : ℕ) (v : ℝ) (z : GraphFKVertex V M) :
    orderedMeshSiteField M id (fun _ => v) z = v / ((M:ℝ)+1) := by
  simp [orderedMeshSiteField]

private theorem weight_tilt (M : ℕ) (s d : E → V) (J : E → ℝ)
    (g v : ℝ) (σ : SpinConfig (GraphFKVertex V M)) :
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshSiteField M id (fun _ => v)) σ =
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun _ => 0) σ * Real.exp (v * meshTotal M σ) := by
  simp only [disorderedIsingWeight, uniform_field, zero_mul, Finset.sum_const_zero, Real.exp_zero,
    mul_one, meshTotal, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

private theorem meshTotal_mean (M : ℕ) (s d : E → GraphFKVertex V M)
    (J : E → ℝ) (x : V) :
    disorderedIsingMean s d J (fun _ => 0) (fun σ => spin (σ (x,0)) * meshTotal M σ) =
      ∑ y, ((M:ℝ)+1)⁻¹ * ∑ t, fkConnectionProb s d J (x,0) (y,t) := by
  rw [show (∑ y, ((M:ℝ)+1)⁻¹ * ∑ t, fkConnectionProb s d J (x,0) (y,t)) =
      ((M:ℝ)+1)⁻¹ * ∑ z, fkConnectionProb s d J (x,0) z by
    rw [Fintype.sum_prod_type, Finset.mul_sum]]
  simp_rw [← disorderedZeroTwoPoint_eq_FK]
  unfold disorderedIsingZeroTwoPoint disorderedIsingMean disorderedLawMean meshTotal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem uniform_mean (M : ℕ) (s d : E → V) (J : E → ℝ) (g v : ℝ) (x : V) :
    orderedLocalGhostMeshMean M s d id J (fun _ => v) g x 0 =
      disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (orderedMeshSiteField M id (fun _ => v)) (fun σ => spin (σ (x,0))) :=
  orderedLocalGhostMeshMean_as_Ising M s d id J (fun _ => v) g x 0

private theorem mesh_response (M : ℕ) (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {g v : ℝ} (hg : 0 < g) (hv : 0 ≤ v) (x : V)
    (hsmall : v * Fintype.card V ≤ 1) :
    v * (∑ y, ((M:ℝ)+1)⁻¹ * ∑ t, fkConnectionProb (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling M J g) (x,0) (y,t)) ≤
    Real.exp (v * Fintype.card V) * orderedLocalGhostMeshMean M s d id J (fun _ => v) g x 0 +
      (v * Fintype.card V)^2 := by
  have m₀ : 0 ≤ orderedLocalGhostMeshMean M s d id J (fun _ => 0) g x 0 :=
    ghostTrotterMean_nonneg M s d id J _ g hg hJ (fun _ => le_rfl) x 0
  have mv : 0 ≤ orderedLocalGhostMeshMean M s d id J (fun _ => v) g x 0 :=
    ghostTrotterMean_nonneg M s d id J _ g hg hJ (fun _ => hv) x 0
  rw [uniform_mean] at m₀ mv
  rw [show orderedMeshSiteField M id (fun _ : V => (0:ℝ)) = fun _ => 0 by
    funext z; simp [uniform_field]] at m₀
  rw [← meshTotal_mean, uniform_mean]
  exact tilt_bound _ _ (fun σ => spin (σ (x,0))) (meshTotal M)
    (disorderedIsingWeight_pos _ _ _ _) (fun σ => by cases σ (x,0) <;> norm_num [spin])
    (meshTotal_abs M) hv hsmall (weight_tilt M s d J g v) m₀ mv

/-- The error is uniform in the number of time slices. -/
theorem criticalMeshSusceptibility_response (L M : ℕ) (b : Boundary)
    {K g v : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) (x : Site L)
    (hsmall : v * Fintype.card (Site L) ≤ 1) :
    v * criticalMeshSusceptibility L M b K g x ≤
    Real.exp (v * Fintype.card (Site L)) *
      orderedLocalGhostMeshMean M (spinSpatialSrc (L := L) (b := b)) spinSpatialDst id
        (fun _ => K) (fun _ => v) g x 0 + (v * Fintype.card (Site L))^2 := by
  unfold criticalMeshSusceptibility criticalMeshMean
  simp_rw [← spinGraphFK_connection_eq_physical]
  exact mesh_response M _ _ (fun _ => K) (fun _ => hK) hg hv x hsmall

end TFIMCKG.Slope
