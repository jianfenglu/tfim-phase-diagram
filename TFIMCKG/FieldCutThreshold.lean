module
public import TFIMCKG.FieldCutThermodynamicLimit
public import Mathlib.Basic.ENNReal.Operations
/-! Horizontal cuts for the true spontaneous magnetization. The extended
threshold is defined even before one knows that a fixed-field ordered
point exists; empty ordered set is correctly assigned +infinity. For a
finite transition it agrees with the real infimum used in the manuscript. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped ENNReal

theorem tfimThermalMagnetization_mem_unit {K g : ℝ} (hK:0≤K) (hg:0≤g) :
    tfimThermalMagnetization K g ∈ Icc 0 1 := by
  obtain ⟨M,hM,hm⟩:=tfimThermalMagnetization_limit hK hg
  apply isClosed_Icc.mem_of_tendsto hm
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact isClosed_Icc.mem_of_tendsto (hM v hv) (Eventually.of_forall (fun R=>thermalCenteredMean_mem_unit R hK hg (le_of_lt hv)))

theorem thermalOrderedSet_iff {K g:ℝ} (hK:0≤K) (hg:0≤g) :
    K∈thermalOrderedSet g ↔ 0<tfimThermalMagnetization K g := by
  constructor
  · rintro ⟨_,m,hm,h⟩
    exact hm.trans_le (h.compare (tfimThermalMagnetization_limit hK hg) hK le_rfl hg le_rfl)
  · intro h;exact ⟨hK,_,h,tfimThermalMagnetization_limit hK hg⟩

theorem tfimThermal_below_above_threshold {K g:ℝ} (hK:0≤K) (hg:0≤g)
    (hOrd:(thermalOrderedSet g).Nonempty) :
    (K<tfimThermalCriticalCoupling g → tfimThermalMagnetization K g=0) ∧
    (tfimThermalCriticalCoupling g<K → 0<tfimThermalMagnetization K g) := by
  constructor
  · intro hcrit
    apply le_antisymm _ (tfimThermalMagnetization_mem_unit hK hg).1
    by_contra! h
    exact hcrit.not_ge (csInf_le (thermalOrdered_bddBelow g) ((thermalOrderedSet_iff hK hg).mpr h))
  · intro hcrit
    obtain ⟨j,hj,hlt⟩ := exists_lt_of_csInf_lt hOrd hcrit
    exact ((thermalOrderedSet_iff hj.1 hg).mp hj).trans_le (tfimThermalMagnetization_parameter_order hj.1 hlt.le hg le_rfl)

def tfimExtendedThreshold (g:ℝ) : ℝ≥0∞ := ⨅j:thermalOrderedSet g, ENNReal.ofReal j.val

theorem tfimExtendedThreshold_field_order {g h:ℝ} (hg:0≤g) (hgh:g≤h) :
    tfimExtendedThreshold g≤tfimExtendedThreshold h := by
  apply le_iInf;intro j
  have hi := thermalOrdered_field_subset hg hgh (fun _ hK=>⟨_,tfimThermalMagnetization_limit hK hg⟩) j.property
  exact iInf_le (fun j:thermalOrderedSet g=>ENNReal.ofReal j.val) ⟨j,hi⟩

theorem tfimExtendedThreshold_eq_ofReal {g:ℝ} (hOrd:(thermalOrderedSet g).Nonempty) :
    tfimExtendedThreshold g=ENNReal.ofReal (tfimThermalCriticalCoupling g) := by
  let : Nonempty (thermalOrderedSet g) := hOrd.to_subtype
  have he : (⨅j:thermalOrderedSet g,(j.val:ℝ))=tfimThermalCriticalCoupling g := by
    unfold iInf tfimThermalCriticalCoupling
    rw [Subtype.range_coe]
  rw [←he,ENNReal.ofReal_iInf];rfl

theorem tfimExtendedThreshold_empty {g:ℝ} (h:thermalOrderedSet g=∅) :
    tfimExtendedThreshold g=⊤ := by simp [tfimExtendedThreshold,h]

/-- In particular, no hypothesis about a finite transition at large g is
needed to exclude order on a subcritical horizontal cut from the classical
axis. The conclusion states the magnetization, not an unproved monotonic
dynamical rate. -/
theorem tfimThermal_horizontal_zero {K g:ℝ} (hK:0≤K) (hg:0≤g)
    (hOrd:(thermalOrderedSet 0).Nonempty) (h:K<tfimThermalCriticalCoupling 0) :
    tfimThermalMagnetization K g=0 := by
  have h0:=(tfimThermal_below_above_threshold hK (le_refl (0:ℝ)) hOrd).1 h
  exact le_antisymm ((tfimThermalMagnetization_parameter_order hK le_rfl le_rfl hg).trans_eq h0)
    (tfimThermalMagnetization_mem_unit hK hg).1
end TFIMCKG
