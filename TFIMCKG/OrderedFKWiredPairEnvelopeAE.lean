module
public import TFIMCKG.OrderedFKWiredPairEnvelope

/-! Almost-everywhere upper envelopes are sufficient: native finite
Poisson and BG codes are simple decoded almost surely, not on every
ambient Boolean word. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem orderedFKWiredPairUpper_measure_limits_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    (C A B : ℕ→Set Ω)
    (hMeas : ∀ n,MeasurableSet (C n) ∧ MeasurableSet (A n) ∧ MeasurableSet (B n))
    (hC : Monotone C) (hA : Antitone A) (hB : Antitone B)
    (hExit : ∀ᵐ ω ∂μ,∀ n m, n≤m → ω∈C m → ω∈orderedFKWiredPairUpper C A B n)
    (hUnique : ∀ᵐ ω ∂μ,ω∈(⋂ n,A n)∩(⋂ n,B n) → ω∈⋃ n,C n) :
    Tendsto (fun n=>μ.real (C n)) atTop (𝓝 (μ.real (⋃ n,C n))) ∧
    Tendsto (fun n=>μ.real (orderedFKWiredPairUpper C A B n)) atTop (𝓝 (μ.real (⋃ n,C n))) := by
  let U := orderedFKWiredPairUpper C A B
  have hU (n : ℕ) : MeasurableSet (U n) :=
    (hMeas n).1.union ((hMeas n).2.1.inter (hMeas n).2.2)
  have ha : ∀ᵐ ω ∂μ,Antitone (fun n=>ω∈U n) := by
    filter_upwards [hExit] with ω hω n m hn hm
    rcases hm with hc|⟨h1,h2⟩
    · exact hω n m hn hc
    · exact Or.inr ⟨hA hn h1,hB hn h2⟩
  have hc := tendsto_measure_iInter_le (μ:=μ) (s:=U)
      (fun n=>(hU n).nullMeasurableSet) ⟨0,measure_ne_top μ _⟩
  have hMeasure (n : ℕ) : μ (⋂ j≤n,U j)=μ (U n) := by
    apply measure_congr
    filter_upwards [ha] with ω hω
    apply propext
    simp only [Set.mem_iInter]
    exact ⟨fun h=>h n le_rfl,fun h j hj=>hω hj h⟩
  have hEq : (⋂ n,U n)=ᵐ[μ](⋃ n,C n) := by
    filter_upwards [hExit,hUnique] with x hEx hx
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
      · exact hEx n m h hm
  rw [measure_congr hEq] at hc
  have hc' := hc.congr hMeasure
  have hReal := ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n,C n))
  exact ⟨hReal.comp (tendsto_measure_iUnion_atTop (μ:=μ) hC),hReal.comp hc'⟩

end TFIMCKG
