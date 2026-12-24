module
public import TFIMCKG.OrderedFKWindowSqueeze
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A decreasing wired upper envelope for pair connectivity. A path
which cannot be retained inside the smaller window must give an
intrinsic first-exit arm from each endpoint. The deterministic
first-exit and uniqueness hypotheses are transparent; this module
does not supply them for the actual marked FK limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

variable {Ω : Type*}

def orderedFKWiredPairUpper (C A B : ℕ→Set Ω) (n : ℕ) : Set Ω :=
  C n∪(A n∩B n)

theorem orderedFKWiredPairUpper_antitone (C A B : ℕ→Set Ω)
    (hA : Antitone A) (hB : Antitone B)
    (hExit : ∀ n m, n≤m → C m ⊆ orderedFKWiredPairUpper C A B n) :
    Antitone (orderedFKWiredPairUpper C A B) := by
  intro n m hnm x hx
  rcases hx with hx|⟨hxa,hxb⟩
  · exact hExit n m hnm hx
  · exact Or.inr ⟨hA hnm hxa,hB hnm hxb⟩

/-- The only possible extra points represent two unbounded arms.
Uniqueness of the unbounded cluster reduces these to intrinsic pairs. -/
theorem orderedFKWiredPairUpper_iInter_eq (C A B : ℕ→Set Ω)
    (hC : Monotone C) (_hA : Antitone A) (_hB : Antitone B)
    (hExit : ∀ n m, n≤m → C m ⊆ orderedFKWiredPairUpper C A B n)
    (hUnique : (⋂ n,A n)∩(⋂ n,B n) ⊆ ⋃ n,C n) :
    (⋂ n,orderedFKWiredPairUpper C A B n)=(⋃ n,C n) := by
  ext x
  constructor
  · intro hx
    by_cases H : x∈⋃ n,C n
    · exact H
    apply hUnique
    have hAB (n : ℕ) : x∈A n∩B n :=
      (Set.mem_iInter.mp hx n).resolve_left (fun h=>H (Set.mem_iUnion.mpr ⟨n,h⟩))
    exact ⟨Set.mem_iInter.mpr (fun n=>(hAB n).1),Set.mem_iInter.mpr (fun n=>(hAB n).2)⟩
  · intro hx
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iInter.mpr
    intro n
    rcases le_total m n with h|h
    · exact Or.inl (hC h hm)
    · exact hExit n m h hm

section Prob
variable [MeasurableSpace Ω]

/-- A.e. uniqueness suffices for the squeeze. The lower windows are
intrinsic; the upper are wired by separately recording both exits. -/
theorem orderedFKWiredPairUpper_measure_limits (μ : Measure Ω) [IsFiniteMeasure μ]
    (C A B : ℕ→Set Ω)
    (hMeas : ∀ n,MeasurableSet (C n) ∧ MeasurableSet (A n) ∧ MeasurableSet (B n))
    (hC : Monotone C) (hA : Antitone A) (hB : Antitone B)
    (hExit : ∀ n m, n≤m → C m ⊆ orderedFKWiredPairUpper C A B n)
    (hUnique : ∀ᵐ ω ∂μ,ω∈(⋂ n,A n)∩(⋂ n,B n) → ω∈⋃ n,C n) :
    Tendsto (fun n=>μ.real (C n)) atTop (𝓝 (μ.real (⋃ n,C n))) ∧
    Tendsto (fun n=>μ.real (orderedFKWiredPairUpper C A B n)) atTop (𝓝 (μ.real (⋃ n,C n))) := by
  have hMono := tendsto_measure_iUnion_atTop (μ:=μ) hC
  have hAnti := tendsto_measure_iInter_atTop (μ:=μ)
    (s:=orderedFKWiredPairUpper C A B)
    (fun n=>((hMeas n).1.union ((hMeas n).2.1.inter (hMeas n).2.2)).nullMeasurableSet)
    (orderedFKWiredPairUpper_antitone C A B hA hB hExit) ⟨0,measure_ne_top μ _⟩
  have hEq : (⋂ n,orderedFKWiredPairUpper C A B n)=ᵐ[μ](⋃ n,C n) := by
    filter_upwards [hUnique] with x hx
    apply propext
    constructor
    · intro h
      by_cases H : x∈⋃ n,C n
      · exact H
      apply hx
      have hAB (n : ℕ) : x∈A n∩B n :=
        (Set.mem_iInter.mp h n).resolve_left (fun h'=>H (Set.mem_iUnion.mpr ⟨n,h'⟩))
      exact ⟨Set.mem_iInter.mpr (fun n=>(hAB n).1),Set.mem_iInter.mpr (fun n=>(hAB n).2)⟩
    · intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      apply Set.mem_iInter.mpr
      intro n
      rcases le_total m n with h|h
      · exact Or.inl (hC h hm)
      · exact hExit n m h hm
  rw [measure_congr hEq] at hAnti
  have hReal := ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n,C n))
  exact ⟨hReal.comp hMono,hReal.comp hAnti⟩

theorem orderedFKWiredPair_moving_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (C A B : ℕ→Set Ω)
    (hMeas : ∀ n,MeasurableSet (C n) ∧ MeasurableSet (A n) ∧ MeasurableSet (B n))
    (hC : Monotone C) (hA : Antitone A) (hB : Antitone B)
    (hExit : ∀ n m, n≤m → C m ⊆ orderedFKWiredPairUpper C A B n)
    (hUnique : ∀ᵐ ω ∂μ,ω∈(⋂ n,A n)∩(⋂ n,B n) → ω∈⋃ n,C n)
    (a : ℕ→ℝ) (lo hi : ℕ→ℕ→ℝ)
    (hLo : ∀ w,Tendsto (lo w) atTop (𝓝 (μ.real (C w))))
    (hHi : ∀ w,Tendsto (hi w) atTop (𝓝 (μ.real (orderedFKWiredPairUpper C A B w))))
    (hLower : ∀ w,∀ᶠ n in atTop,lo w n≤a n)
    (hUpper : ∀ w,∀ᶠ n in atTop,a n≤hi w n) :
    Tendsto a atTop (𝓝 (μ.real (⋃ n,C n))) := by
  obtain ⟨hL,hU⟩ :=
    orderedFKWiredPairUpper_measure_limits μ C A B hMeas hC hA hB hExit hUnique
  exact orderedFK_window_Tendsto_from_same_test_bounds hL hU hLo hHi hLower hUpper

end Prob
end TFIMCKG
