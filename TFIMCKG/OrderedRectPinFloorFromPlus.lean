module
public import TFIMCKG.OrderedAllPlusPinMonotone
public import TFIMCKG.OrderedRectPhysicalPlusDomain
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Uniform hard-pin rectangle magnetization floor from the ordinary
DLR finite-plus domination at one fixed reference coupling. Coupling
monotonicity is proved using the exact collapsed finite FK law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

theorem rectPinMean_coupling_mono (n h : ℕ) (u k g : ℝ) (hu : 0≤u) (huk : u≤k) (hg : 0<g)
    (z : RectPinVertex n h) : rectPinMean n h u g z≤rectPinMean n h k g z :=
  orderedAllPlusPinnedQuantumMean_mono rectPinSrc rectPinDst
    (rectPinBottom n h) (rectPinPositive n h) (rectPin_disjoint n h)
    _ _ (fun _ => hu) (fun _ => huk) g hg z

private theorem orderedAllPlusPinMesh_observed_pin_eq_one
    {V E : Type*} [Fintype V] [Fintype E] (s d : E→V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E→ℝ) {x : V} (hx : x∈lo ∨ x∈hi) :
    fkPinnedExpectation s d lo hi J true (fun z => spin (z x))=1 := by
  have hZ := fkPinnedSpinPartition_pos_of_disjoint s d lo hi hd J true
  unfold fkPinnedExpectation
  have hN :
      (∑ z : V→Bool,if fkPins lo hi true z then spin (z x)*fkSpinWeight s d J z else 0) =
        fkPinnedSpinPartition s d lo hi J true := by
    unfold fkPinnedSpinPartition
    apply Finset.sum_congr (by ext; simp)
    intro z _
    by_cases hz : fkPins lo hi true z
    · have hh : z x = true := by
        rcases hx with hx|hx
        · exact hz.1 x hx
        · exact hz.2 x hx
      simp [hz,hh,spin]
    · simp [hz]
  rw [hN,div_self hZ.ne']

private theorem orderedAllPlusPinQuantum_observed_pin_eq_one
    {V E : Type*} [Fintype V] [Fintype E] (s d : E→V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E→ℝ) (g : ℝ) (hg : 0<g) {x : V} (hx : x∈lo ∨ x∈hi) :
    graphPinnedQuantumMean s d J g lo hi true (fun z => spin (z x))=1 := by
  have h := graphFKExpectation_tendsto_quantumMean s d J g hg lo hi hd true
    (fun z => spin (z x)) (fun _=>0)
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr (fun M => ?_)
  symm
  apply orderedAllPlusPinMesh_observed_pin_eq_one _ _ _ _ (graphPinColumns_disjoint M hd)
  rcases hx with hx|hx
  · exact Or.inl (by simpa [graphPinColumns] using hx)
  · exact Or.inr (by simpa [graphPinColumns] using hx)

theorem rectPinMean_eq_one_of_pin (n h : ℕ) (u g : ℝ) (_hu : 0≤u) (hg : 0<g)
    (z : RectPinVertex n h) (hz : z∈rectPinBottom n h∪rectPinPositive n h) :
    rectPinMean n h u g z=1 :=
  orderedAllPlusPinQuantum_observed_pin_eq_one rectPinSrc rectPinDst
    (rectPinBottom n h) (rectPinPositive n h) (rectPin_disjoint n h) (fun _=>u) g hg (Finset.mem_union.mp hz)

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Physical DLR at one coupling with finite-plus boundary domination.
The queried rectangle is the open lattice region from the exact chart,
not a limiting correlation or an assumed rectangle magnetization floor.
The conditional comparison itself is an external infinite-volume Gibbs
input, valid for the actual exterior sigma-algebra. -/
structure OrderedRectPlusDLR (μ : Measure Ω) (σ : (ℤ×ℤ)→Ω→ℝ) (u g : ℝ) where
  outside : ℕ→ℕ→MeasurableSpace Ω
  sub : ∀ n h, outside n h≤m₀
  finite_plus_dominates : ∀ n h (z : RectPinVertex n h),
    orderedRectPinPhysicalSite n h z∈orderedRectPlusDomain n h →
    ∀ᵐ ω ∂μ, μ[σ (orderedRectPinPhysicalSite n h z) | outside n h] ω≤rectPinMean n h u g z

theorem orderedRectPinFloor_of_one_point_plus
    (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : (ℤ×ℤ)→Ω→ℝ)
    (hσ : ∀ x, Integrable (σ x) μ) (hBound : ∀ᵐ ω ∂μ, σ (0,0) ω≤1)
    (p u v g : ℝ) (hu : 0≤u) (hg : 0<g)
    (hMean : (∫ω, σ (0,0) ω ∂μ)=p)
    (hTranslate : ∀ x,(∫ω, σ x ω ∂μ)=(∫ω, σ (0,0) ω ∂μ))
    (D : OrderedRectPlusDLR μ σ u g) :
    ∀ n h : ℕ,∀ k∈Set.Icc u v,∀ x (i : ℕ),i≤h+1 →
      p≤rectPinMean n h k g (rectPinColumn n h x i) := by
  have hp₁ : p≤1 := by
    have h := integral_mono_ae (hσ (0,0)) (integrable_const (1:ℝ)) hBound
    simpa [hMean] using h
  intro n h k hk x i hi
  let z := rectPinColumn n h x i
  apply le_trans ?_ (rectPinMean_coupling_mono n h u k g hu hk.1 hg z)
  by_cases hz : orderedRectPinPhysicalSite n h z∈orderedRectPlusDomain n h
  · let F := σ (orderedRectPinPhysicalSite n h z)
    letI : IsFiniteMeasure (μ.trim (D.sub n h)) := isFiniteMeasure_trim (D.sub n h)
    have H := integral_mono_ae (μ:=μ) (f:= μ[F | D.outside n h]) integrable_condExp
      (integrable_const (rectPinMean n h u g z)) (D.finite_plus_dominates n h z hz)
    rw [integral_condExp (D.sub n h)] at H
    simpa [F,hTranslate,hMean] using H
  · have hp : z∈rectPinBottom n h∪rectPinPositive n h := by
      by_contra hnot
      exact hz ((orderedRectPinPhysicalSite_interior_iff n h z).mpr hnot)
    rw [rectPinMean_eq_one_of_pin n h u g hu hg z hp]
    exact hp₁

end TFIMCKG
