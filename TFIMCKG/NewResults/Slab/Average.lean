module

public import TFIMCKG.NewResults.Slab.Aggregate

/-!
# Returning to the original measure on colors

The scale in the calculation with a fixed exterior cancels pointwise
in that exterior. Swapping the two free columns with the registered
ones removes the multiplicity without any disintegration argument.
-/

@[expose] public noncomputable section
namespace TFIMCKG

private theorem slab_change_weights {P : Type} [Fintype P] {W w F G : P → ℝ} {Z E D : ℝ}
    (hZ : 0 < Z) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hm : ∀ p, Z * w p ≤ E * W p ∧ W p ≤ 4 * E * (Z * w p))
    (hF : ∀ p, 0 ≤ F p) (hG : ∀ p, 0 ≤ G p)
    (h : ∑ p, w p * F p ≤ D * ∑ p, w p * G p) :
    ∑ p, W p * F p ≤ (4 * E^2 * D) * ∑ p, W p * G p := by
  have hl : Z * ∑ p, w p * G p ≤ E * ∑ p, W p * G p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm p).1 (hG p)
  calc
    _ ≤ 4*E * (Z * ∑ p, w p * F p) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (hF p)
      rw [mul_assoc (4*E)]
      exact (hm p).2
    _ ≤ 4*E * (Z * (D * ∑ p, w p * G p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hZ.le) (by positivity)
    _ = 4*E*D * (Z * ∑ p, w p * G p) := by ring
    _ ≤ 4*E*D * (E * ∑ p, W p * G p) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

variable {L M : ℕ} {b : Boundary} {i j : Site L} {K g D : ℝ}
    {u : Fin (M+1) → ℝ} {T : Finset (Fin (M+1))}

theorem slabPaint_comparison (hij : i ≠ j) (b : Boundary) (hK : 0 ≤ K) (hg : 0 < g)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (hD : 0 ≤ D)
    (F G : SpinConfig (FKTrotterVertex L M) → ℝ) (hF : ∀ c, 0 ≤ F c) (hG : ∀ c, 0 ≤ G c)
    (h : ∀ c : SpinConfig (FKTrotterVertex L M),
      ∑ p, slabTraceMass (slabJumpRate M g) p * F (slabPaint i j c p) ≤
        D * ∑ p, slabTraceMass (slabJumpRate M g) p * G (slabPaint i j c p)) :
    let W := replicaMass (fkTrotterSrc (b := b)) fkTrotterDst (slabCycleCoupling g u)
    ∑ c, W c * F c ≤ (4 * Real.exp (16*K)^2 * D) * ∑ c, W c * G c := by
  intro W
  have hn : 0 < (Fintype.card (SlabTraces M) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← sum_slabPaint hij, mul_left_comm (↑(Fintype.card (SlabTraces M)) : ℝ),
    ← sum_slabPaint hij, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨Z,hZ,hW⟩ := slabPaint_mass hij b hK hg hu c
  exact slab_change_weights (W := fun p => W (slabPaint i j c p))
    (w := slabTraceMass (M := M) (slabJumpRate M g))
    (F := fun p => F (slabPaint i j c p)) (G := fun p => G (slabPaint i j c p))
    hZ (Real.exp_pos _).le hD hW (fun _ => hF _) (fun _ => hG _) (h c)

/-- Uniform factor from the two weight comparisons, the two orders
of matching, and the pair of crossings. -/
def slabComparisonFactor (K D : ℝ) :=
  4 * Real.exp (16*K)^2 * (8 * D * (1 + 16*K)^2)

theorem slabComparisonFactor_pos (hK : 0 ≤ K) (hD : 0 < D) :
    0 < slabComparisonFactor K D := by
  unfold slabComparisonFactor
  positivity

theorem SlabLocalEstimate.average (H : SlabLocalEstimate i j
    (slabCycleCoupling (b := b) g u) T (slabJumpRate M g) D)
    (hij : i ≠ j) (hK : 0 ≤ K) (hg : 0 < g) (hu : ∀ t, u t ∈ Set.Icc (K/2) K)
    (hD : 0 ≤ D) (h : Bool) (a z : FKTrotterVertex L M) :
    let J := slabCycleCoupling (b := b) (L := L) g u
    let W := replicaMass fkTrotterSrc fkTrotterDst J
    ∑ c, W c * slabMatchSum i j J Finset.univ c h a z ≤
      slabComparisonFactor K D * ∑ c, W c * slabMatchSum i j J T c h a z := by
  intro J W
  have hJ (e) : 0 ≤ J e :=
    slabCycleCoupling_nonneg hg (fun t => (div_nonneg hK (by norm_num)).trans (hu t).1) e
  let X := replicaCrossCost fkTrotterSrc fkTrotterDst (slabExterior i j) J
  have hx : 0 ≤ X := replicaCrossCost_nonneg _ _ _ hJ
  have hx' : X ≤ 16*K :=
    (replicaCrossCost_le_slabCharge i j hJ).trans (sum_slabCharge_le i j b hK (fun t => (hu t).2) g)
  unfold slabComparisonFactor
  refine slabPaint_comparison hij b hK hg hu (by positivity)
    (fun c => slabMatchSum i j J Finset.univ c h a z) (fun c => slabMatchSum i j J T c h a z)
    (fun c => slabMatchSum_nonneg i j hJ _ c h a z)
    (fun c => slabMatchSum_nonneg i j hJ _ c h a z) ?_
  intro c
  refine (H.aggregate hD (slabJumpRate_pos M hg) hJ c h a z).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun p _ =>
    mul_nonneg (slabTraceMass_pos (slabJumpRate_pos M hg) p).le
      (slabMatchSum_nonneg i j hJ T _ h a z))
  change 8 * D * (1+X)^2 ≤ _
  gcongr

theorem sum_slabCycleResponse_mul_sq (e : ↥(bonds L b)) (g : ℝ) (u : Fin (M+1) → ℝ)
    (a z : FKTrotterVertex L M) (T : Finset (Fin (M+1))) :
    let J := slabCycleCoupling (b := b) (L := L) g u
    let W := replicaMass fkTrotterSrc fkTrotterDst J
    (∑ t ∈ T, slabCycleResponse g u a z e t) *
      (∑ s, fkSpinWeight fkTrotterSrc fkTrotterDst J s)^2 =
    2 * ∑ h : Bool, ∑ c, W c *
      slabMatchSum (fkSpatialEdgePair e).1 (fkSpatialEdgePair e).2 J T c h a z := by
  intro J W
  let X (t : Fin (M+1)) := ((fkSpatialEdgePair e).1,t)
  let Y (t : Fin (M+1)) := ((fkSpatialEdgePair e).2,t)
  rw [Finset.sum_mul]
  change ∑ t ∈ T, isingPairCov fkTrotterSrc fkTrotterDst J a z (X t) (Y t) * _ = _
  simp only [isingPairCov_match, ← Finset.mul_sum]
  refine congrArg (2 * ·) ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun h c => W c * slabMatchSum (fkSpatialEdgePair e).1 (fkSpatialEdgePair e).2 J T c h a z)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rfl

theorem SlabLocalBound.response (H : SlabLocalBound K g) (hK : 0 ≤ K) (hg : 0 < g) :
    SlabResponseBound K g := by
  obtain ⟨D,hD,h⟩ := H
  refine ⟨slabComparisonFactor K D,slabComparisonFactor_pos hK hD,?_⟩
  intro L M r hr hM b u hu T hT a z e
  let i := (fkSpatialEdgePair e).1
  let j := (fkSpatialEdgePair e).2
  have hij : i ≠ j := (fkSpatialEdge_ends e).choose_spec.choose_spec.1
  have hi := h L M r hr hM b u hu T hT e i j (.inl ⟨rfl,rfl⟩) hij
  let J := slabCycleCoupling (L := L) (b := b) g u
  have hp : 0 < ∑ s, fkSpinWeight fkTrotterSrc fkTrotterDst J s :=
    disorderedSpinNormalized_den_pos _ fun _ => Finset.prod_pos fun _ _ => Real.exp_pos _
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc (slabComparisonFactor K D), sum_slabCycleResponse_mul_sq,
    sum_slabCycleResponse_mul_sq, mul_left_comm (slabComparisonFactor K D), Finset.mul_sum
      (a := slabComparisonFactor K D)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g' _ =>
    hi.average hij hK hg hu hD.le g' a z) (by norm_num)

end TFIMCKG
