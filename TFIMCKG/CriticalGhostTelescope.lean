module
public import TFIMCKG.OrderedGhostTilt
public import TFIMCKG.CriticalBoundaryTelescope

/-! The ghost-cluster coupling supplies the actual finite ordered
boundary average on the finite FK graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E U : Type*} [Fintype V] [Fintype E] [Fintype U]

/-- The plus/minus ghost-conditioned difference is the average of the
ordered exterior telescope in the unconditioned zero-field joint law. -/
theorem criticalGhost_spin_telescope (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (u : V) (out : U → V) (F : (U → Bool) → ℝ)
    (c : U → ℝ) (ht : ∀ x (a b : U → Bool), a x = false → b x = true →
      (∀ y, y ≠ x → a y = b y) → F b - F a ≤ c x) :
    2 * fkJointSpinAverage src dst J (fun s => spin (s u) * F (s ∘ out)) ≤
      ∑ x : U, c x * fkFreeAverage src dst J (fun a =>
        if fkIntrinsicConnected src dst a u (out x) then 1 else 0) := by
  classical
  let h (s : V → Bool) := F (s ∘ out)
  let Zed := fkFreePartition src dst J
  let W (a : E → Bool) (s : V → Bool) := fkJointWeight src dst J a s
  let G (x : U) (a : E → Bool) : ℝ :=
    if fkIntrinsicConnected src dst a u (out x) then 1 else 0
  have hd : 0 < Zed := fkFreePartition_pos src dst J hJ
  have hw (as : (E → Bool) × (V → Bool)) : 0 ≤ W as.1 as.2 := by
    unfold W fkJointWeight
    split
    · exact fkBondWeight_nonneg J hJ _
    · exact le_rfl
  have htelescope := criticalBoundary_average_telescope F c
    (fun as : (E → Bool) × (V → Bool) => W as.1 as.2) hw
    (fun as x => fkGhostPaint src dst as.1 u false as.2 (out x))
    (fun as x => fkGhostPaint src dst as.1 u true as.2 (out x))
    (fun as x => fkGhostPaint_ordered src dst as.1 u as.2 (out x))
    ht
  simp_rw [fkGhostPaint_difference, Fintype.sum_prod_type] at htelescope
  have hleft (a : E → Bool) :
      (∑ s, W a s * (h (fkGhostPaint src dst a u true s) -
        h (fkGhostPaint src dst a u false s))) =
        2 * ∑ s, W a s * (spin (s u) * h s) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [fkGhostPaint_sum_eq_twice_conditional, fkGhostPaint_sum_eq_twice_conditional,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by cases hs : s u <;> simp [spin, W]
  have hright (x : U) (a : E → Bool) :
      (∑ s, W a s * G x a) = fkFreeBondMarginal src dst J a * G x a := by
    rw [← Finset.sum_mul]
    rfl
  have hW : ∑ s, ∑ a, W a s = Zed := by rw [Finset.sum_comm]; rfl
  change 2 * ((∑ s, ∑ a, (spin (s u) * h s) * W a s) / (∑ s, ∑ a, W a s)) ≤
    ∑ x : U, c x * ((∑ a, fkFreeBondMarginal src dst J a * G x a) / Zed)
  rw [hW, ← mul_div_assoc, Finset.sum_comm (f := fun s a => (spin (s u) * h s) * W a s)]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_div_iff_of_pos_right hd).2
  have h2 (a : E → Bool) :
      (∑ s, W a s * (h (fkGhostPaint src dst a u true s) -
        h (fkGhostPaint src dst a u false s))) =
        2 * ∑ s, (spin (s u) * h s) * W a s := by
    refine (hleft a).trans (congrArg (fun z : ℝ => 2*z) ?_)
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  rw [Finset.mul_sum]
  simp_rw [← h2, ← hright]
  exact htelescope

end TFIMCKG
