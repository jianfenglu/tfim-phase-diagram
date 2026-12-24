module
public import TFIMCKG.OrderedFKFinitePhysicalMarkLaw

/-! Analytic empty-configuration anchoring for a local reference
window. When k grows by at most one per inserted mark, the ratio
of true local FK densities is bounded by 2^N divided by the bare
empty probability. A separately exact tag-split registration is
required to apply this to an actual spatial window. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal ENNReal

theorem orderedLocalEmptyAnchor_normalized_integral_le
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    (ν : Measure A) (η : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (empty : A) (hEmpty : 0<ν.real {empty})
    (W : A×B→ℝ) (H f : A→ℝ) (B0 : B→ℝ)
    (hW : Measurable W) (hf : Measurable f)
    (hWI : Integrable W (ν.prod η))
    (hBI : Integrable B0 η) (hBpos : 0<∫y,B0 y ∂η)
    (hHI : Integrable (fun x=>H x*f x) ν)
    (hW0 : ∀ p,0≤W p) (hB0 : ∀ y,0≤B0 y) (hf0 : ∀ x,0≤f x)
    (ha : ∀ y,W (empty,y)=B0 y)
    (hb : ∀ p,W p≤H p.1*B0 p.2) :
    ((∫p,W p*f p.1 ∂ν.prod η)/(∫p,W p ∂ν.prod η))≤
      (∫x,H x*f x ∂ν)/(ν.real {empty}) := by
  let D := ({empty} : Set A).indicator (1 : A→ℝ)
  have hDI : Integrable D ν := (integrable_const (1:ℝ)).indicator (measurableSet_singleton empty)
  have hN (p : A×B) : D p.1*B0 p.2≤W p := by
    by_cases he : p.1=empty
    · have hh : W p=B0 p.2 := by rcases p with ⟨x,y⟩; cases he; exact ha y
      rw [hh]
      simp [D,Set.indicator,he]
    · simpa [D,Set.indicator,he] using hW0 p
  have hD : ν.real {empty}*(∫y,B0 y ∂η)≤∫p,W p ∂ν.prod η := by
    have hI : Integrable (fun p : A×B=>D p.1*B0 p.2) (ν.prod η) := hDI.smul_prod hBI
    have h := integral_mono hI hWI hN
    rw [integral_prod_mul] at h
    have hE : (∫x,D x ∂ν)=ν.real {empty} := integral_indicator_one (measurableSet_singleton empty)
    rwa [hE] at h
  have hB (p : A×B) : W p*f p.1≤(H p.1*f p.1)*B0 p.2 := by
    have h := mul_le_mul_of_nonneg_right (hb p) (hf0 p.1)
    calc
      _ ≤ (H p.1*B0 p.2)*f p.1 := h
      _ = _ := by ring
  have hIR : Integrable (fun p : A×B=>(H p.1*f p.1)*B0 p.2) (ν.prod η) := hHI.smul_prod hBI
  have hIF : Integrable (fun p : A×B=>W p*f p.1) (ν.prod η) := hIR.mono'
    (hW.mul (hf.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun p=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW0 p) (hf0 p.1))]
      exact hB p)
  have hUpper : (∫p,W p*f p.1 ∂ν.prod η)≤(∫x,H x*f x ∂ν)*(∫y,B0 y ∂η) := by
    have h := integral_mono hIF hIR hB
    rwa [integral_prod_mul (f := fun x => H x * f x) (g := B0)] at h
  have hA0 : 0≤∫x,H x*f x ∂ν := by
    have hPos : 0≤∫p,W p*f p.1 ∂ν.prod η := integral_nonneg (fun p=>mul_nonneg (hW0 p) (hf0 p.1))
    exact nonneg_of_mul_nonneg_left (hPos.trans hUpper) hBpos
  have hz : 0<∫p,W p ∂ν.prod η := (mul_pos hEmpty hBpos).trans_le hD
  apply (div_le_div_iff₀ hz hEmpty).mpr
  calc
    _ ≤ ((∫x,H x*f x ∂ν)*(∫y,B0 y ∂η))*ν.real {empty} :=
      mul_le_mul_of_nonneg_right hUpper hEmpty.le
    _ = (∫x,H x*f x ∂ν)*(ν.real {empty}*(∫y,B0 y ∂η)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hA0

theorem orderedFKMarkPower_local_ratio
    {A B : Type} (N : A→ℕ) (k : A×B→ℕ) (empty : A)
    (hInsert : ∀ p,k p≤k (empty,p.2)+N p.1) (p : A×B) :
    (2:ℝ)^(k p)≤(2:ℝ)^(N p.1)*(2:ℝ)^(k (empty,p.2)) := by
  rw [←pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) (hInsert p)

end TFIMCKG
