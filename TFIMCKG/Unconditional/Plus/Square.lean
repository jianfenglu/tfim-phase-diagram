module

public import TFIMCKG.Unconditional.Plus.Box
public import TFIMCKG.Unconditional.Plus.Variation
public import TFIMCKG.OrderedRectSquarePhysicalBonds
public import TFIMCKG.FieldCutTranslatedVolume

/-!
# Comparing centered spins to the spatial average

The same larger square contains a translate of the smaller square centered
at each of its sites. This makes one central plus mean a lower bound for
the full spatial average. In the free square, enlarging the volume bounds
the average by a centered positive-field mean.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Plus
open scoped Classical

theorem free_mean (R : ℕ) (K g v : ℝ) (hg : 0 < g) (x : Site (2*R+1)) :
    boxMean R K g v 0 x = tfimLongitudinalFiniteMean (2*R+1) .free K g v x := by
  rw [boxMean_zero_wall R K g v hg x]
  let f := Equiv.ofBijective (orderedRectSquarePhysicalBond (2*R))
    ⟨orderedRectSquarePhysicalBond_inj _, orderedRectSquarePhysicalBond_surj _⟩
  have he : orderedIncidenceIso (Equiv.refl (Site (2*R+1))) f
      orderedRectBondSrc orderedRectBondDst spinSpatialSrc spinSpatialDst :=
    orderedRectSquarePhysicalBond_incidence (2*R)
  have hi := orderedLocalGhostQuantumMean_iso (Equiv.refl (Site (2*R+1))) f
    (Equiv.refl (Site (2*R+1))) orderedRectBondSrc orderedRectBondDst
    spinSpatialSrc spinSpatialDst id id he (fun _ => rfl) (fun _ => K) (fun _ => K)
    (fun _ => v) (fun _ => v) (fun _ => rfl) (fun _ => rfl) g hg x
  exact hi.trans (fieldGhost_quantumMean_eq (2*R+1) .free K g v x)

private theorem exists_fit {r R : ℕ} (h : 2*r < R) (x : Site (2*r+1)) :
    ∃ dx dy, ∃ fit : OrderedDisplacedSquareFit r R dx dy,
      orderedDisplacedDLRVertexEquiv fit (.inl x) = criticalBoxCenter R := by
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  let fit : OrderedDisplacedSquareFit r R (R-x.1.val) (R-x.2.val) :=
    ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨_, _, fit, ?_⟩
  apply Prod.ext <;> apply Fin.ext
  · change R-x.1.val+x.1.val = R
    omega
  · change R-x.2.val+x.2.val = R
    omega

theorem thermal_le_box {r R : ℕ} (h : 2*r < R) {K g v : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) :
    thermalCenteredMean R K g v ≤ boxMean r K g v K (criticalBoxCenter r) := by
  obtain ⟨dx, dy, fit, he⟩ := exists_fit h (criticalBoxCenter r)
  have hi := outer_le_inner fit hK hg hv (le_refl (0 : ℝ)) (criticalBoxCenter r)
  rw [he, free_mean R K g v hg] at hi
  exact hi

theorem center_le_site {r R : ℕ} (h : 2*r < R) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (x : Site (2*r+1)) :
    boxMean R K g 0 K (criticalBoxCenter R) ≤ boxMean r K g 0 K x := by
  obtain ⟨dx, dy, fit, he⟩ := exists_fit h x
  have hi := outer_le_inner_zero fit hK hg x
  rwa [he] at hi

private theorem comparison_square (r : ℕ) {K g v : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) :
    v * (∑ x, boxMean r K g 0 K x) ≤
    v * (∑ x, tfimLongitudinalFiniteMean (2*r+1) .free K g v x) +
      Fintype.card (CriticalSquareExit r) * K := by
  have h := comparison orderedRectBondSrc orderedRectBondDst (fun _ => K)
    (criticalExitInner r) (fun _ => hK) hK hv.le hg
  simp_rw [boxMean_zero_bulk r K g K hg, ← free_mean r K g v hg, boxMean_zero_wall r K g v hg]
  exact h

private theorem divide_area {M F L K v : ℝ} (hL : 0 < L) (hv : 0 < v)
    (h : v * (L*L * M) ≤ v * (L*L * F) + 4 * L * K) :
    M ≤ F + (4*K/v)/L := by
  rw [← sub_le_iff_le_add', div_div, le_div_iff₀ (mul_pos hv hL)]
  apply (mul_le_mul_iff_right₀ hL).mp
  linarith only [h]

/-- The explicit wall penalty is the ratio of the number of crossing
bonds to the number of sites, multiplied by K/v. -/
theorem large_le {r R : ℕ} (h : 2*r < R) {K g v : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) :
    boxMean R K g 0 K (criticalBoxCenter R) ≤
    thermalCenteredMean (r+r) K g v + (4*K/v)/(2*(r:ℝ)+1) := by
  let M := boxMean R K g 0 K (criticalBoxCenter R)
  let F := thermalCenteredMean (r+r) K g v
  have hp (x : Site (2*r+1)) : M ≤ boxMean r K g 0 K x := center_le_site h hK hg x
  have hu (x : Site (2*r+1)) : tfimLongitudinalFiniteMean (2*r+1) .free K g v x ≤ F :=
    (fieldMean_offcenter_sandwich (R := r) (k := r) le_rfl x
      (by have := x.1.isLt; omega) (by have := x.2.isLt; omega) hK hg.le hv.le).2
  have hi : v * (∑ _x : Site (2*r+1), M) ≤
      v * (∑ _x : Site (2*r+1), F) + Fintype.card (CriticalSquareExit r) * K :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hp x)) hv.le).trans
      ((comparison_square r hK hg hv).trans (add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hu x)) hv.le) le_rfl))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, CriticalSquareExit,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat] at hi
  exact divide_area (by positivity) hv hi

end TFIMCKG.Plus
