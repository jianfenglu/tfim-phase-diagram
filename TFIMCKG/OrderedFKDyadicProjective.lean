module
public import TFIMCKG.OrderedFKDyadicCode

/-! A compact extension of positive-cylinder limits to a consistent
countable mark code. This is deliberately not a decoded continuum
FK probability law. Occupancy nesting is a closed local condition. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

variable {Γ : Type} [Countable Γ]

theorem orderedFKDyadic_bad_finite (d : Γ→Bool) (tag : Γ) (n i : ℕ) :
    let A : Set (OrderedFKDyadicIndex Γ→Bool) :=
      {X | X (tag,n,i) ≠
        if d tag then X (tag,n+1,2*i) && X (tag,n+1,2*i+1)
        else X (tag,n+1,2*i) || X (tag,n+1,2*i+1)}
    OrderedFiniteRationalObservable (A.indicator (1 : (OrderedFKDyadicIndex Γ→Bool)→ℝ)) := by
  dsimp only
  let u : OrderedFKDyadicIndex Γ := (tag,n,i)
  let v : OrderedFKDyadicIndex Γ := (tag,n+1,2*i)
  let w : OrderedFKDyadicIndex Γ := (tag,n+1,2*i+1)
  let S : Finset (OrderedFKDyadicIndex Γ) := {u,v,w}
  let F (a : S→Bool) : ℝ := if a ⟨u,by simp [S]⟩ ≠
      (if d tag then a ⟨v,by simp [S]⟩ && a ⟨w,by simp [S]⟩
      else a ⟨v,by simp [S]⟩ || a ⟨w,by simp [S]⟩) then 1 else 0
  refine ⟨S,F,?_⟩
  funext X
  by_cases h : X (tag,n,i) = (if d tag then X (tag,n+1,2*i) && X (tag,n+1,2*i+1)
       else X (tag,n+1,2*i) || X (tag,n+1,2*i+1)) <;> simp [Set.indicator,F,u,v,w,h]

theorem orderedFKDyadic_consistent_ae_of_multitime
    (νs : ℕ→Measure (OrderedFKDyadicIndex Γ→Bool)) (ν : Measure (OrderedFKDyadicIndex Γ→Bool))
    [IsFiniteMeasure ν]
    (d : Γ→Bool) (hConv : OrderedMultitimeCylinderConvergence νs ν)
    (hFinite : ∀ R,∀ᵐ X ∂νs R,OrderedFKDyadicConsistent d X) :
    ∀ᵐ X ∂ν,OrderedFKDyadicConsistent d X := by
  unfold OrderedFKDyadicConsistent
  apply ae_all_iff.mpr
  intro tag
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  let A : Set (OrderedFKDyadicIndex Γ→Bool) :=
    {X | X (tag,n,i) ≠
      if d tag then X (tag,n+1,2*i) && X (tag,n+1,2*i+1)
      else X (tag,n+1,2*i) || X (tag,n+1,2*i+1)}
  have hAf := orderedFKDyadic_bad_finite d tag n i
  have hA : MeasurableSet A := by
    let F := A.indicator (1 : (OrderedFKDyadicIndex Γ→Bool)→ℝ)
    have hm : Measurable F := orderedFiniteRationalObservable_measurable hAf
    have hpre : A=F ⁻¹' ({1} : Set ℝ) := by
      ext X
      by_cases hx : X∈A <;> simp [F,Set.indicator,hx]
    rw [hpre]
    exact hm (measurableSet_singleton 1)
  have hLim := orderedMultitimeCylinder_finiteObservable_tendsto νs ν hConv _ hAf
  have h0 (R : ℕ) : (∫X,A.indicator (1 : (OrderedFKDyadicIndex Γ→Bool)→ℝ) X ∂νs R)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hFinite R] with X hX
    have hXA : X∉A := fun h=>h (hX tag n i)
    simp [Set.indicator_of_notMem hXA]
  have hL := hLim.congr (fun R=>h0 R)
  have hE := tendsto_nhds_unique hL (tendsto_const_nhds (x:=(0:ℝ)))
  change (∫X,A.indicator (1 : (OrderedFKDyadicIndex Γ→Bool)→ℝ) X ∂ν)=0 at hE
  rw [integral_indicator_one hA] at hE
  have hnull : ν A=0 := ( (ENNReal.toReal_eq_zero_iff (ν A)).mp hE).resolve_right (measure_ne_top ν A)
  simpa [ae_iff,A] using hnull

theorem orderedFKDyadic_consistent_limit_exists
    (νs : ℕ→ProbabilityMeasure (OrderedFKDyadicIndex Γ→Bool)) (d : Γ→Bool)
    (hFinite : ∀ R,∀ᵐ X ∂(νs R : Measure (OrderedFKDyadicIndex Γ→Bool)),OrderedFKDyadicConsistent d X)
    (hPos : ∀ S : Finset (OrderedFKDyadicIndex Γ), ∃ p : ℝ,Tendsto
      (fun n=>(νs n : Measure (OrderedFKDyadicIndex Γ→Bool)).real (orderedPositiveRationalCylinder S))
      atTop (𝓝 p)) :
    ∃ ν : ProbabilityMeasure (OrderedFKDyadicIndex Γ→Bool),
      OrderedMultitimeCylinderConvergence (fun n=>(νs n : Measure (OrderedFKDyadicIndex Γ→Bool))) ν ∧
      ∀ᵐ X ∂(ν : Measure (OrderedFKDyadicIndex Γ→Bool)),OrderedFKDyadicConsistent d X := by
  obtain ⟨ν,hν⟩ := orderedProbabilityMeasure_tendsto_of_positive_limits νs hPos
  have h := orderedMultitimeCylinder_of_weak νs ν hν
  exact ⟨ν,h,orderedFKDyadic_consistent_ae_of_multitime _ _ d h hFinite⟩

end TFIMCKG
