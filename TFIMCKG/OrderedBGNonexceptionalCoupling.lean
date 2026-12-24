module
public import TFIMCKG.OrderedBGPositiveFieldUnits
public import Mathlib.Analysis.Real.Cardinality

/-! Choose an intermediate coupling avoiding the countable exceptional
set, in the literal Björnberg–Grimmett raw bridge/cut units. No FK
equality or pressure differentiability theorem is asserted here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set

/-- Raw bridge/cut ratio at inverse temperature g with cut intensity 1. -/
def orderedBGRawRatio (g K : ℝ) : ℝ := 2*K/g

theorem orderedBGRawRatio_injective (g : ℝ) (hg : 0<g) :
    Function.Injective (orderedBGRawRatio g) := by
  intro x y h
  unfold orderedBGRawRatio at h
  have h' := (div_left_inj' hg.ne').mp h
  linarith only [h']

theorem ordered_BG_ratio_exceptional_preimage_countable (g : ℝ) (hg : 0<g)
    (S : Set ℝ) (hS : S.Countable) : ((orderedBGRawRatio g) ⁻¹' S).Countable :=
  hS.preimage (orderedBGRawRatio_injective g hg)

theorem ordered_BG_exists_between_nonexceptional (g lo hi : ℝ) (hg : 0<g)
    (hlt : lo<hi) (S : Set ℝ) (hS : S.Countable) :
    ∃ v : ℝ,lo<v ∧ v<hi ∧ orderedBGRawRatio g v∉S := by
  by_contra h
  have hsub : Set.Ioo lo hi⊆(orderedBGRawRatio g) ⁻¹' S := by
    intro v hv
    change orderedBGRawRatio g v∈S
    by_contra hvS
    exact h ⟨v,hv.1,hv.2,hvS⟩
  have hC : (Set.Ioo lo hi).Countable :=
    (ordered_BG_ratio_exceptional_preimage_countable g hg S hS).mono hsub
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hC
  rw [Cardinal.mk_Ioo_real hlt] at hcard
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hcard

theorem ordered_BG_exists_two_strict_couplings (g K : ℝ) (hg : 0<g)
    (hgt : tfimThermalCriticalCoupling g<K) (S : Set ℝ) (hS : S.Countable) :
    ∃ u v : ℝ, tfimThermalCriticalCoupling g<u ∧ u<v ∧ v<K ∧ orderedBGRawRatio g v∉S := by
  obtain ⟨v,hv,hvK,hvS⟩ := ordered_BG_exists_between_nonexceptional g
    (tfimThermalCriticalCoupling g) K hg hgt S hS
  obtain ⟨u,hu,huv⟩ := exists_between hv
  exact ⟨u,v,hu,huv,hvK,hvS⟩

end TFIMCKG
