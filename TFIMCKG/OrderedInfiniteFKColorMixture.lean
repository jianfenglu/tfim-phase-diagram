module
public import TFIMCKG.OrderedInfiniteFreeAxialFloor
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Edwards--Sokal coloring at a nonexceptional comparison point. A
literal iid fair tape colors the indexed finite FK clusters. The free
law paints the unique unbounded cluster with one additional fair bit;
the wired plus/minus laws use a fixed sign. Geometry and coloring-law
registration remain physical premises, not the mixture conclusion. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped ENNReal Classical

def orderedFKFairBitLaw : Measure Bool :=
  ((1/2:ℝ≥0∞) • Measure.dirac true) + ((1/2:ℝ≥0∞) • Measure.dirac false)

instance : IsProbabilityMeasure orderedFKFairBitLaw := by
  constructor
  norm_num [orderedFKFairBitLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

def orderedFKFairColorTape : Measure (ℕ→Bool) :=
  Measure.infinitePi (fun _ : ℕ => orderedFKFairBitLaw)

instance : IsProbabilityMeasure orderedFKFairColorTape := by
  unfold orderedFKFairColorTape
  infer_instance

variable {G : Type*} [MeasurableSpace G]

/-- A measurable class address for each finite cluster. Its construction
(e.g. from the first rational-time label in a cluster) is part of the
infinite FK representation. Unbounded membership is the literal radius
exhaustion from the axial supplier. -/
structure OrderedInfiniteFKColorAddresses
    (μ : Measure G) (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G) where
  address : G→OrderedContinuumFKPoint→ℕ
  address_measurable : ∀ p, Measurable (fun w => address w p)
  unbounded_measurable : ∀ p, MeasurableSet (orderedContinuumFKUnbounded inside p)
  finite_class_address : ∀ᵐ w ∂μ, ∀ p q,
    w ∉ orderedContinuumFKUnbounded inside p → w ∉ orderedContinuumFKUnbounded inside q →
    (address w p = address w q ↔ w ∈ orderedContinuumFKReached inside p q)
  at_most_one_unbounded : ∀ᵐ w ∂μ, ∀ p q,
    w ∈ orderedContinuumFKUnbounded inside p → w ∈ orderedContinuumFKUnbounded inside q →
    w ∈ orderedContinuumFKReached inside p q

def orderedInfiniteFKPaint
    (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G)
    (addr : G→OrderedContinuumFKPoint→ℕ)
    (state : (G × (ℕ→Bool)) × Bool) (p : OrderedContinuumFKPoint) : Bool :=
  if state.1.1∈orderedContinuumFKUnbounded inside p then state.2
  else state.1.2 (addr state.1.1 p)

private theorem orderedFKRandomTapeEval_measurable
    {A : Type*} [MeasurableSpace A] (addr : A→ℕ) (tape : A→ℕ→Bool)
    (ha : Measurable addr) (ht : Measurable tape) :
    Measurable (fun z => tape z (addr z)) := by
  apply measurable_to_countable'
  intro b
  have h : (fun z => tape z (addr z)) ⁻¹' {b} =
      ⋃ j : ℕ, (addr ⁻¹' {j}) ∩ ((fun z => tape z j) ⁻¹' {b}) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun hz => ⟨addr z,rfl,hz⟩,by rintro ⟨j,rfl,hj⟩; exact hj⟩
  rw [h]
  exact MeasurableSet.iUnion (fun j =>
    (ha (measurableSet_singleton j)).inter
      (((measurable_pi_apply j).comp ht) (measurableSet_singleton b)))

theorem orderedInfiniteFKPaint_measurable
    {μ : Measure G} {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G}
    (A : OrderedInfiniteFKColorAddresses μ inside) :
    Measurable (orderedInfiniteFKPaint inside A.address) := by
  apply Measurable.of_eval
  intro p
  unfold orderedInfiniteFKPaint
  exact Measurable.ite
    ((measurable_fst.comp measurable_fst) (A.unbounded_measurable p))
    measurable_snd
    (orderedFKRandomTapeEval_measurable _ _
      ((A.address_measurable p).comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst))

theorem orderedInfiniteFKPaint_class_rules
    {μ : Measure G} {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G}
    (A : OrderedInfiniteFKColorAddresses μ inside) :
    ∀ᵐ w ∂μ, ∀ (tape : ℕ→Bool) (b : Bool) (p q : OrderedContinuumFKPoint),
      (w∈orderedContinuumFKUnbounded inside p → w∈orderedContinuumFKUnbounded inside q →
        w∈orderedContinuumFKReached inside p q ∧
        orderedInfiniteFKPaint inside A.address ((w,tape),b) p=b ∧
        orderedInfiniteFKPaint inside A.address ((w,tape),b) q=b) ∧
      (w∉orderedContinuumFKUnbounded inside p → w∉orderedContinuumFKUnbounded inside q →
        w∈orderedContinuumFKReached inside p q →
        orderedInfiniteFKPaint inside A.address ((w,tape),b) p=
          orderedInfiniteFKPaint inside A.address ((w,tape),b) q) := by
  filter_upwards [A.finite_class_address,A.at_most_one_unbounded] with w hF hU tape b p q
  constructor
  · intro hp hq
    exact ⟨hU p q hp hq,by simp [orderedInfiniteFKPaint,hp],by simp [orderedInfiniteFKPaint,hq]⟩
  · intro hp hq hC
    have hAddr := (hF p q hp hq).2 hC
    simp [orderedInfiniteFKPaint,hp,hq,hAddr]

/-- Exact measurable readout analogue: the free colored law is a
half-mixture at a coupling where the underlying geometry agrees.
The three registration equalities refer to the physical laws obtained
by the actual coloring, not to a preassumed equality of those laws. -/
theorem orderedInfiniteFK_free_eq_half_plus_minus
    {Ω : Type*} [MeasurableSpace Ω]
    (geomFree geomWired : Measure G) [IsProbabilityMeasure geomFree]
    (hGeom : geomFree=geomWired)
    (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G)
    (A : OrderedInfiniteFKColorAddresses geomFree inside)
    (read : (OrderedContinuumFKPoint→Bool)→Ω) (hread : Measurable read)
    (μf μp μm : Measure Ω)
    (hFree : μf=Measure.map (read∘orderedInfiniteFKPaint inside A.address)
      ((geomFree.prod orderedFKFairColorTape).prod orderedFKFairBitLaw))
    (hPlus : μp=Measure.map (fun z => read (orderedInfiniteFKPaint inside A.address (z,true)))
      (geomWired.prod orderedFKFairColorTape))
    (hMinus : μm=Measure.map (fun z => read (orderedInfiniteFKPaint inside A.address (z,false)))
      (geomWired.prod orderedFKFairColorTape)) :
    μf=(1/2:ℝ≥0∞) • (μp+μm) := by
  let ν := geomFree.prod orderedFKFairColorTape
  let P := read∘orderedInfiniteFKPaint inside A.address
  have hP : Measurable P := hread.comp (orderedInfiniteFKPaint_measurable A)
  rw [← hGeom] at hPlus hMinus
  rw [hFree,hPlus,hMinus]
  change Measure.map P (ν.prod orderedFKFairBitLaw) =
    (1/2:ℝ≥0∞) • (Measure.map (fun z => P (z,true)) ν + Measure.map (fun z => P (z,false)) ν)
  rw [orderedFKFairBitLaw,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.map_add _ _ hP,Measure.map_smul _ hP.aemeasurable,Measure.map_smul _ hP.aemeasurable,
    Measure.prod_dirac,Measure.prod_dirac,
    Measure.map_map hP measurable_prodMk_right,Measure.map_map hP measurable_prodMk_right,smul_add]
  all_goals rfl

end TFIMCKG
