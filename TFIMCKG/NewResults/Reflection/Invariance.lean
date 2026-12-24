module

public import TFIMCKG.NewResults.Reflection.Isometry

/-!
# Isometry invariance of the two parity graphs

Appendix J.3.1, p. 122, L4961–4964. Summing the two endpoint contributions
of each edge makes the binary incidence independent of its orientation.
Reindexing only the second graph then preserves the product law for each
fixed isometry, hence also for an independent uniform isometry.
-/

public section
namespace TFIMCKG

variable {w h M : ℕ} [NeZero w] (z : Bool × Fin w)

/-- Reflection exchanges the endpoint contributions of a horizontal edge.
The sum counts both ends even for a loop. -/
@[simp] theorem binaryIncidence_shiftShape (P : CylinderShape w h M)
    (v : GraphFKVertex (CylinderVertex w h) M) :
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ shiftShape z h M P) (shiftMeshVertex z h M v) =
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ P) v := by
  simp only [binaryIncidence_apply, Finset.sum_filter, ← Finset.sum_add_distrib]
  symm
  refine Fintype.sum_equiv (shiftMeshEdge z h M) _ _ fun e => ?_
  simp only [Function.comp_apply, shiftShape_shiftMeshEdge]
  rcases shiftMeshEdge_endpoints z e with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · simp only [hs, hd, Equiv.apply_eq_iff_eq]
  · simp only [hs, hd, Equiv.apply_eq_iff_eq, add_comm]

@[simp] theorem binaryIncidence_shiftShape_eq_zero_iff (P : CylinderShape w h M) :
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ shiftShape z h M P) = 0 ↔
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ P) = 0 := by
  simp only [funext_iff, Pi.zero_apply]
  rw [← (shiftMeshVertex z h M).forall_congr_right]
  simp only [binaryIncidence_shiftShape]

/-- Isometries preserve each unnormalized parity weight on the periodic mesh. -/
@[simp] theorem cycleMass_shiftShape (K g : ℝ) (P : CylinderShape w h M) :
    cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K K K) g) (shiftShape z h M P) =
      cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K K K) g) P := by
  simp only [cycleMass_eq, binaryIncidence_shiftShape_eq_zero_iff]
  split
  · symm
    refine Fintype.prod_equiv (shiftMeshEdge z h M) _ _ fun e => ?_
    rw [shiftShape_shiftMeshEdge, graphFKCoupling_shiftMeshEdge]
  · rfl

/-- Reindex the second graph while keeping the first fixed, before normalization. -/
theorem sum_cycleMass_mul_shiftShape (K g : ℝ)
    (F : CylinderShape w h M → CylinderShape w h M → ℝ) :
    let μ : CylinderShape w h M → ℝ := cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
    (∑ P, ∑ Q, μ P * μ Q * F P (shiftShape z h M Q)) =
      ∑ P, ∑ Q, μ P * μ Q * F P Q := by
  intro μ
  refine Finset.sum_congr rfl fun P _ => ?_
  refine Fintype.sum_equiv (shiftShape z h M) _ _ fun Q => ?_
  rw [show μ (shiftShape z h M Q) = μ Q from cycleMass_shiftShape z K g Q]

/-- The two normalized unconditioned parity laws remain independent under
a fixed isometry applied to the second graph. -/
theorem sum_iidMass_shiftShape (K g : ℝ)
    (F : CylinderShape w h M × CylinderShape w h M → ℝ) :
    letI : Fintype (CylinderShape w h M) := inferInstance
    let ρ : CylinderShape w h M → ℝ := cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
    let μ := fun P => ρ P / ∑ R, ρ R
    (∑ t, iidMass μ t * F (t.1, shiftShape z h M t.2)) =
      ∑ t, iidMass μ t * F t := by
  intro ρ μ
  let _ : Fintype (CylinderShape w h M) := inferInstance
  let e := (Equiv.refl (CylinderShape w h M)).prodCongr (shiftShape z h M)
  refine Fintype.sum_equiv e _ _ fun t => ?_
  have hμ : μ (shiftShape z h M t.2) = μ t.2 :=
    congrArg (· / ∑ R, ρ R) (cycleMass_shiftShape z K g t.2)
  change μ t.1 * μ t.2 * F (e t) = μ t.1 * μ (shiftShape z h M t.2) * F (e t)
  rw [hμ]

/-- Averaging the transformed product law over an independent uniform shift. -/
theorem sum_uniform_iidMass_shiftShape (K g : ℝ)
    (F : CylinderShape w h M × CylinderShape w h M → ℝ) :
    letI : Fintype (CylinderShape w h M) := inferInstance
    let ρ : CylinderShape w h M → ℝ := cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
    let μ := fun P => ρ P / ∑ R, ρ R
    (∑ z : Bool × Fin w, ∑ t, iidMass μ t * F (t.1, shiftShape z h M t.2)) /
        Fintype.card (Bool × Fin w) = ∑ t, iidMass μ t * F t := by
  intro ρ μ
  let _ : Fintype (CylinderShape w h M) := inferInstance
  have he (z : Bool × Fin w) :
      (∑ t, iidMass μ t * F (t.1, shiftShape z h M t.2)) = ∑ t, iidMass μ t * F t :=
    sum_iidMass_shiftShape z K g F
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end TFIMCKG
