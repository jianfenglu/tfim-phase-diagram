module

public import TFIMCKG.NewResults.Thermal.Normalize
public import TFIMCKG.NewResults.Transfer.Torus
import TFIMCKG.NewResults.Winding.Weight
import TFIMCKG.OrderedClassicalBorn

/-!
# Thermal cylinder partitions and their ratios

Appendix I.1.1, L4514–4516, and I.5.1, L4678. Keep both seam
strengths explicit. One temporal normalization per spatial site cancels
in a seam difference and when comparing a doubled volume with two
copies of the original volume.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter
open scoped Topology

/-- Log of the physical TFIM trace, with wrap strengths `X` and `Y`. -/
def thermalCylinderLogZ (K g X Y : ℝ) (w h : ℕ) :=
  Real.log (partitionFunction (graphTFIM (cylinderSrc (w := w) (h := h)) cylinderDst
    (cylinderCoupling K X Y) g))

/-- Negative log ratio for reversing the transverse seam. -/
def thermalSeamLoss (K g X : ℝ) (w h : ℕ) :=
  thermalCylinderLogZ K g X K w h - thermalCylinderLogZ K g X (-K) w h

/-- The exponential of the negative loss is the ratio of the two actual traces. -/
theorem exp_neg_thermalSeamLoss (K g X : ℝ) (w h : ℕ) :
    Real.exp (-thermalSeamLoss K g X w h) =
      partitionFunction (graphTFIM (cylinderSrc (w := w) (h := h)) cylinderDst
        (cylinderCoupling K X (-K)) g) /
      partitionFunction (graphTFIM (cylinderSrc (w := w) (h := h)) cylinderDst
        (cylinderCoupling K X K) g) := by
  rw [thermalSeamLoss, neg_sub, Real.exp_sub, thermalCylinderLogZ, thermalCylinderLogZ,
    Real.exp_log (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _)),
    Real.exp_log (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _))]

theorem thermalCylinderLogZ_continuous (K X Y : ℝ) (w h : ℕ) :
    Continuous (fun g => thermalCylinderLogZ K g X Y w h) :=
  graphTFIM_logPartition_continuous _ _ _

theorem thermalSeamLoss_continuous (K X : ℝ) (w h : ℕ) :
    Continuous (fun g => thermalSeamLoss K g X w h) :=
  (thermalCylinderLogZ_continuous K X K w h).sub (thermalCylinderLogZ_continuous K X (-K) w h)

/-- The counting-measure partition requires one correction per site. -/
theorem cylinderLogZ_tendsto (K g X Y : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => cylinderLogZ K g X Y M w h +
      (w : ℝ) * h * graphTransferLogPerSite g M) atTop (𝓝 (thermalCylinderLogZ K g X Y w h)) := by
  simpa only [cylinderLogZ, thermalCylinderLogZ, CylinderVertex, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
    using graphFieldLogZ_tendsto (cylinderSrc (w := w) (h := h)) cylinderDst
      (cylinderCoupling K X Y) g hg

/-- A transverse sign changes no temporal factors. -/
theorem seamLoss_tendsto (K g X : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => seamLoss K g X M w h) atTop (𝓝 (thermalSeamLoss K g X w h)) := by
  refine ((cylinderLogZ_tendsto K g X K hg w h).sub
    (cylinderLogZ_tendsto K g X (-K) hg w h)).congr fun M => ?_
  exact add_sub_add_right_eq_sub _ _ _

/-- The seam strengths on the doubled and original cylinders may differ. -/
theorem cylinderLogZ_double_sub_tendsto (K g X Y X' Y' : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => cylinderLogZ K g X' Y' M (w+w) h - 2 * cylinderLogZ K g X Y M w h)
      atTop (𝓝 (thermalCylinderLogZ K g X' Y' (w+w) h - 2 * thermalCylinderLogZ K g X Y w h)) := by
  refine ((cylinderLogZ_tendsto K g X' Y' hg (w+w) h).sub
    ((cylinderLogZ_tendsto K g X Y hg w h).const_mul 2)).congr fun M => ?_
  rw [Nat.cast_add]
  ring

theorem cylinderLogZ_double_tendsto (K g X Y : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => cylinderLogZ K g X Y M (w+w) h - 2 * cylinderLogZ K g X Y M w h)
      atTop (𝓝 (thermalCylinderLogZ K g X Y (w+w) h - 2 * thermalCylinderLogZ K g X Y w h)) :=
  cylinderLogZ_double_sub_tendsto K g X Y X Y hg w h

/-- The bare spatial-site factors cancel in the normalized double cover. -/
theorem cylinderLogZ_double_ratio_tendsto (K g X Y : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => Real.exp (cylinderLogZ K g X Y M (w+w) h) /
      Real.exp (cylinderLogZ K g X Y M w h) ^ 2) atTop
      (𝓝 (Real.exp (thermalCylinderLogZ K g X Y (w+w) h) /
        Real.exp (thermalCylinderLogZ K g X Y w h) ^ 2)) := by
  simpa only [Real.exp_sub, two_mul, Real.exp_add, sq]
    using (cylinderLogZ_double_tendsto K g X Y hg w h).rexp

/-- Coordinate exchange holds for the physical partition, including at zero field. -/
theorem thermalCylinderLogZ_swap (K g X Y : ℝ) (hg : 0 ≤ g) (w h : ℕ) :
    thermalCylinderLogZ K g X Y w h = thermalCylinderLogZ K g Y X h w := by
  have h₁ := (thermalCylinderLogZ_continuous K X Y w h).continuousWithinAt
    (x := g) (s := Set.Ioi g)
  have h₂ := (thermalCylinderLogZ_continuous K Y X h w).continuousWithinAt
    (x := g) (s := Set.Ioi g)
  refine tendsto_nhds_unique h₁.tendsto (h₂.tendsto.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hg.trans_lt hu
  refine tendsto_nhds_unique (cylinderLogZ_tendsto K u Y X hu' h w)
    ((cylinderLogZ_tendsto K u X Y hu' w h).congr fun M => ?_)
  rw [cylinderLogZ_swap, mul_comm (w : ℝ) (h : ℝ)]

/-- Equality of the square Hamiltonians for simple grids. A one-slot
constant trajectory identifies the two spatial bond energies. -/
theorem graphTFIM_square_eq_hamiltonian {L : ℕ} (hL : 3 ≤ L) (b : Boundary) (K g : ℝ) :
    graphTFIM (cylinderSrc (w := L) (h := L)) cylinderDst
      (cylinderCoupling K (seamStrength b K) (seamStrength b K)) g = hamiltonian L b K g := by
  have he (s : SpinConfig (Site L)) : graphBondEnergy cylinderSrc cylinderDst
      (cylinderCoupling K (seamStrength b K) (seamStrength b K)) s = K * bondSum b s := by
    have h := rodGridWeight_eq_cylinder (M := 0) b hL K g (fun i _ => s i)
    rw [rodGridWeight_eq_exp, cylinderAction, Real.exp_injective.eq_iff, add_left_inj] at h
    have hs := fkSpatialSpinWeight_eq_boltzmann L b K s
    rw [fkSpinWeight, ← Real.exp_sum, Real.exp_injective.eq_iff] at hs
    simp [rodBondAction, traceProduct, -Fintype.sum_sum_type] at h
    exact h.symm.trans hs
  unfold graphTFIM hamiltonian
  simp only [he, neg_mul]
  congr!

/-- In particular the unsigned periodic square is the original finite TFIM. -/
theorem thermalCylinderLogZ_square {L : ℕ} (hL : 3 ≤ L) (K g : ℝ) :
    thermalCylinderLogZ K g K K L L =
      Real.log (partitionFunction (hamiltonian L .periodic K g)) := by
  rw [← graphTFIM_square_eq_hamiltonian hL]
  rfl

end TFIMCKG
