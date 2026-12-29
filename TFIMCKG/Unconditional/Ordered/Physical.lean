module
public import TFIMCKG.Unconditional.Plus.Limit
public import TFIMCKG.FieldCutShortSlabNonempty
public import TFIMCKG.OrderedNativeFromBGMovingWired
public import TFIMCKG.OrderedHardRectPhysicalDLRLimit
public import TFIMCKG.OrderedSingletonPhysicalChart

/-! # Physical data for the ordered branch

In the bridge/cut ratio ρ the spatial coupling is gρ/2. A longitudinal
field γ in these coordinates corresponds to gγ in the unit-circle
thermodynamic limit. The plus-wall limit supplies the same magnetization. -/

@[expose] public noncomputable section
namespace TFIMCKG.Ordered
open Filter MeasureTheory
open scoped Topology NNReal

private theorem sum_singletons (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] :
    MeasurableSingletonClass (X ⊕ Y) := by
  constructor
  rintro (x|y)
  · simpa only [Set.image_singleton] using (measurableSet_singleton x).inl_image
  · simpa only [Set.image_singleton] using (measurableSet_singleton y).inr_image

theorem centered : ∀ r i : ℕ, MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1)) :=
  fun _ _ => sum_singletons _ _

theorem hard : ∀ n h i : ℕ, MeasurableSingletonClass
    (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i)) :=
  fun _ _ _ => sum_singletons _ _

theorem single : ∀ R, ∀ x : Site (2*R+1),
    MeasurableSingletonClass (OrderedSingletonSite x ⊕ OrderedSingletonOutside x) :=
  fun _ _ => sum_singletons _ _

theorem physical_fields (g : ℝ) (hg : 0 < g) :
    OrderedBGFieldRegistration g
      (fun ρ γ => thermalInfinitePositiveField (g*ρ/2) g (g*γ))
      (fun ρ => tfimThermalMagnetization (g*ρ/2) g) := by
  constructor
  · intro ρ hρ γ hγ
    exact thermalPositiveField_tendsto (by positivity) hg.le (mul_pos hg hγ).le
  · intro ρ hρ
    obtain ⟨F,hF,hlim⟩ := tfimThermalMagnetization_limit (K := g*ρ/2) (by positivity) hg.le
    have hs : Tendsto (fun γ : ℝ => g*γ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      simpa only [zero_mul, mul_zero, id_eq, mul_comm] using
        (Filter.TendstoNhdsWithinIoi.mul_const (b:=g) hg
          (tendsto_id : Tendsto (fun γ : ℝ => γ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))))
    refine (hlim.comp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact tendsto_nhds_unique (hF _ (mul_pos hg hγ))
      (thermalPositiveField_tendsto (by positivity) hg.le (mul_pos hg hγ).le)

/-- Both registrations and nonemptiness of the ordered set, at the same field. -/
theorem registrations (g : ℝ≥0) (hg : 0 < (g:ℝ)) :
    ∃ (B : ℝ → ℕ → ℝ) (M : ℝ → ℝ → ℝ) (m : ℝ → ℝ),
      OrderedBGFieldRegistration g M m ∧ OrderedBGWiredOnePointRegistration g B m ∧
        (orderedBGPositiveSet m).Nonempty := by
  let m (ρ : ℝ) := tfimThermalMagnetization ((g:ℝ)*ρ/2) g
  let B (ρ : ℝ) (R : ℕ) := orderedBGFinitePlusGhostMean R ((g:ℝ)*ρ/2) g
  refine ⟨B,_,m,physical_fields g hg,⟨fun _ _ _ => rfl,?_⟩,?_⟩
  · intro ρ hρ
    exact orderedBGFinitePlusGhostMean_tendsto g hg _ (by positivity)
  · have h := tfim_thermalOrderedSet_nonempty g hg.le
    rw [ordered_BG_thermalOrderedSet_eq g hg _ m (physical_fields g hg)] at h
    obtain ⟨_,ρ,hρ,_⟩ := h
    exact ⟨ρ,hρ⟩

end TFIMCKG.Ordered
