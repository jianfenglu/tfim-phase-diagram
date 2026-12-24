module
public import TFIMCKG.OrderedNativeFromMultitimePureLimits
public import TFIMCKG.OrderedSparseMeshFromGHS

/-! Exact a.e. measurable representative of the physical integrated column.
The two sides are *not* identified pointwise on unsupported paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval BigOperators
variable {Ω : Type} [m₀ : MeasurableSpace Ω]

def orderedSparseRationalColumn (P : Ω→(ℤ×ℤ)→ℝ→Bool) (j : ℕ) (w : Ω) : ℝ :=
  orderedRationalSpinColumn (orderedWorldlineRationalRead (P w)) ((j:ℤ),0)

theorem orderedSparseRationalColumn_measurable
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (j : ℕ) : Measurable (orderedSparseRationalColumn P j) :=
  (orderedRationalSpinColumn_measurable ((j:ℤ),(0:ℤ))).comp
    (orderedRationalPathReadout_measurable P hEval)

theorem orderedSparseRationalColumn_abs_le
    (P : Ω→(ℤ×ℤ)→ℝ→Bool) (j : ℕ) (w : Ω) :
    |orderedSparseRationalColumn P j w|≤1 :=
  orderedRationalSpinColumn_abs_le _ _

theorem orderedSparseRationalColumn_ae_eq (μ : Measure Ω)
    (P : Ω→(ℤ×ℤ)→ℝ→Bool) (hS : orderedPhysicalWorldlineSupport μ P) (j : ℕ) :
    orderedSparseRationalColumn P j =ᵐ[μ] orderedSparsePhysicalColumn P j := by
  filter_upwards [hS ((j:ℤ),0)] with w hw
  exact orderedRationalSpinColumn_read (P w) ((j:ℤ),0) hw

theorem orderedSparseRationalColumn_remote
    (P : Ω→(ℤ×ℤ)→ℝ→Bool) (r j : ℕ) (hj : r<j) :
    @Measurable Ω ℝ (orderedCenteredRealOutside r P) _ (orderedSparseRationalColumn P j) := by
  have hout : ((j:ℤ),(0:ℤ)) ∉ Set.range (orderedCenteredPhysicalSite r) := by
    rintro ⟨x,hx⟩
    have he := congrArg Prod.fst hx
    have hlt := x.1.isLt
    change (x.1.val:ℤ)-(r:ℤ)=(j:ℤ) at he
    omega
  let xOut : OrderedCenteredOutsideGlobal r := ⟨((j:ℤ),0),hout⟩
  let Pout := fun w (z : OrderedCenteredOutsideGlobal r)=>P w z.val
  let R : Ω→OrderedUnitRodArray (OrderedCenteredOutsideGlobal r) :=
    fun w=>orderedWorldlineRealRead (Pout w)
  have hR : @Measurable Ω _ (orderedCenteredRealOutside r P) _ R :=
    fun C hC=>⟨C,hC,rfl⟩
  let T := fun X : OrderedRationalRodArray (OrderedCenteredOutsideGlobal r) => orderedRationalSpinColumn X xOut
  have hT : Measurable T := orderedRationalSpinColumn_measurable xOut
  change @Measurable Ω ℝ (orderedCenteredRealOutside r P) _
    (T ∘ orderedWorldlineRationalFromReal ∘ R)
  exact hT.comp (orderedWorldlineRationalFromReal_measurable.comp hR)

theorem orderedSparseRationalColumnTilt_ae_eq (μ : Measure Ω)
    (P : Ω→(ℤ×ℤ)→ℝ→Bool) (hS : orderedPhysicalWorldlineSupport μ P)
    (t : ℝ) (k : ℕ) (pos : Fin k→ℕ) :
    orderedSparseColumnTilt (orderedSparseRationalColumn P) t k pos =ᵐ[μ]
      orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin k=>orderedSparseRationalColumn_ae_eq μ P hS (pos j))]
    with w hw
  unfold orderedSparseColumnTilt
  simp_rw [hw]

theorem orderedPhysicalSpatialSpin_integrable_of_eval (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (x : ℤ×ℤ) : Integrable (orderedPhysicalSpatialSpin P x) μ := by
  have he : Measurable (fun w=>P w x 0) := hEval x ⟨0,by norm_num⟩
  apply (integrable_const (1:ℝ)).mono'
    ((measurable_of_countable spin).comp he).aestronglyMeasurable
  exact ae_of_all _ (fun w=>by change ‖spin (P w x 0)‖ ≤ 1; cases P w x 0 <;> norm_num [spin,Real.norm_eq_abs])

end TFIMCKG
