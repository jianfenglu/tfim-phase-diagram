module

public import TFIMCKG.NewResults.Thermal.Cylinder
import TFIMCKG.NewResults.Lift.Torus
import TFIMCKG.NewResults.Bootstrap.Transverse

/-!
# Pullback inequalities for rectangular thermal tori

Appendix I.5.1, p. 113, L4665–4678. The cover doubles one period.
The comparison of the ordinary cover is with the twist in that same
direction, whereas the pulled-back sign is in the other direction.
The two base twists need not agree on a rectangle.
-/

public section
namespace TFIMCKG

open Filter

/-- The two comparisons of (I.9) on any rectangular mesh. The first
seam is expressed as a transverse seam after interchanging the axes. -/
theorem seamLoss_transverse_ratio_rectangle (K g : ℝ) (M : ℕ)
    {w : ℕ} (hw : 1 ≤ w) (h : ℕ) (hK : 0 ≤ K) (hg : 0 < g) :
    let Dx := Real.exp (-seamLoss K g K M h w)
    let Dy := Real.exp (-seamLoss K g K M w h)
    let R := Real.exp (cylinderLogZ K g K K M (w+w) h) /
      Real.exp (cylinderLogZ K g K K M w h) ^ 2
    Dx ≤ R ∧ R * (1 - Real.exp (-seamLoss K g K M (w+w) h)) ≤ 1 - Dy ^ 2 := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex h w) M
      (cylinderCoupling (w := h) (h := w) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have hp := sheetPartition_pullback (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ (transverseSwap h w M) (horizontalSwap h w M)
  dsimp only at hp ⊢
  rw [horizontalSwap_coupling, transverseSwap_coupling, sheetPartition_transverseSwap_eq_exp hw,
    sheetPartition_transverseSwap_eq_exp hw] at hp
  simp only [seamLoss, neg_sub, Real.exp_sub]
  rw [cylinderLogZ_swap K g K (-K) M w h, cylinderLogZ_swap K g K K M w h]
  exact hp

/-- At fixed spatial size all three seam ratios and the cover ratio
converge. Continuity in the transverse field includes the classical endpoint. -/
theorem thermalSeamLoss_transverse_ratio_rectangle (K g : ℝ)
    {w : ℕ} (hw : 1 ≤ w) (h : ℕ) (hK : 0 ≤ K) (hg : 0 ≤ g) :
    let Dx := Real.exp (-thermalSeamLoss K g K h w)
    let Dy := Real.exp (-thermalSeamLoss K g K w h)
    let R := Real.exp (thermalCylinderLogZ K g K K (w+w) h) /
      Real.exp (thermalCylinderLogZ K g K K w h) ^ 2
    Dx ≤ R ∧ R * (1 - Real.exp (-thermalSeamLoss K g K (w+w) h)) ≤ 1 - Dy ^ 2 := by
  let D := fun a b u => Real.exp (-thermalSeamLoss K u K a b)
  let R := fun u => Real.exp (thermalCylinderLogZ K u K K (w+w) h) /
    Real.exp (thermalCylinderLogZ K u K K w h) ^ 2
  have hd (a b : ℕ) : Continuous (D a b) := (thermalSeamLoss_continuous K K a b).neg.rexp
  have hr : Continuous R := (thermalCylinderLogZ_continuous K K K (w+w) h).rexp.div
    ((thermalCylinderLogZ_continuous K K K w h).rexp.pow 2)
    (fun _ => pow_ne_zero _ (Real.exp_ne_zero _))
  have hc : IsClosed {u | D h w u ≤ R u ∧ R u * (1 - D (w+w) h u) ≤ 1 - D w h u ^ 2} :=
    (isClosed_le (hd h w) hr).inter (isClosed_le (hr.mul (continuous_const.sub (hd (w+w) h)))
      (continuous_const.sub ((hd w h).pow 2)))
  refine closure_minimal (s := Set.Ioi 0) ?_ hc (show g ∈ closure (Set.Ioi 0) by
    rw [closure_Ioi]; exact hg)
  intro u hu
  have hs (a b : ℕ) := (seamLoss_tendsto K u K hu a b).neg.rexp
  have ht := cylinderLogZ_double_ratio_tendsto K u K K hu w h
  have hm (M : ℕ) := seamLoss_transverse_ratio_rectangle K u M hw h hK hu
  exact ⟨le_of_tendsto_of_tendsto' (hs h w) ht (fun M => (hm M).1),
    le_of_tendsto_of_tendsto' (ht.mul ((hs (w+w) h).const_sub 1))
      (((hs w h).pow 2).const_sub 1) (fun M => (hm M).2)⟩

/-- Physical (I.9) for both orientations, written directly in terms of
the finite TFIM partition functions with their original seam couplings. -/
theorem thermal_torus_cover_ratios (K g : ℝ) {w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h)
    (hK : 0 ≤ K) (hg : 0 ≤ g) :
    let Z := fun (a b : ℕ) (X Y : ℝ) => partitionFunction
      (graphTFIM (cylinderSrc (w := a) (h := b)) cylinderDst (cylinderCoupling K X Y) g)
    let Dx := fun a b => Z a b (-K) K / Z a b K K
    let Dy := fun a b => Z a b K (-K) / Z a b K K
    let Rx := Z (w+w) h K K / Z w h K K ^ 2
    let Ry := Z w (h+h) K K / Z w h K K ^ 2
    (Dx w h ≤ Rx ∧ Rx * (1 - Dy (w+w) h) ≤ 1 - Dy w h ^ 2) ∧
      (Dy w h ≤ Ry ∧ Ry * (1 - Dx w (h+h)) ≤ 1 - Dx w h ^ 2) := by
  have hx := thermalSeamLoss_transverse_ratio_rectangle K g hw h hK hg
  have hy := thermalSeamLoss_transverse_ratio_rectangle K g hh w hK hg
  dsimp only at hx hy ⊢
  simp only [thermalSeamLoss, neg_sub, Real.exp_sub] at hx hy
  rw [thermalCylinderLogZ_swap K g K (-K) hg h w, thermalCylinderLogZ_swap K g K K hg h w]
    at hx hy
  rw [thermalCylinderLogZ_swap K g K (-K) hg (h+h) w,
    thermalCylinderLogZ_swap K g K K hg (h+h) w] at hy
  simpa only [thermalCylinderLogZ,
    Real.exp_log (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _))] using And.intro hx hy

end TFIMCKG
