module
public import TFIMCKG.OrderedFKWiredPairEnvelope
public import Mathlib.MeasureTheory.Measure.Real

/-! Finite joint trace convergence from one-sided event envelopes.
A common coupling of finite laws is unnecessary: under each law the
difference between an upper bit and the actual bit has probability
exactly the difference of their one-coordinate probabilities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def orderedFKEventWord (E : I→Set Ω) (ω : Ω) : I→Bool :=
  fun i=>decide (ω∈E i)

def orderedFKEventWordSet (E : I→Set Ω) (B : Set (I→Bool)) : Set Ω :=
  orderedFKEventWord E ⁻¹' B

omit [Fintype I] in
theorem orderedFKEventWord_measurable (E : I→Set Ω) (hE : ∀ i,MeasurableSet (E i)) :
    Measurable (orderedFKEventWord E) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable'
  intro b
  cases b
  · have he : (fun c=>orderedFKEventWord E c i) ⁻¹' ({false}:Set Bool)=(E i)ᶜ := by
      ext c
      by_cases h : c∈E i <;> simp [orderedFKEventWord,h]
    rw [he]
    exact (hE i).compl
  · have he : (fun c=>orderedFKEventWord E c i) ⁻¹' ({true}:Set Bool)=E i := by
      ext c
      by_cases h : c∈E i <;> simp [orderedFKEventWord,h]
    rw [he]
    exact hE i

theorem orderedFKEventWord_error (μ : Measure Ω) [IsFiniteMeasure μ]
    (L U : I→Set Ω) (hL : ∀ i,MeasurableSet (L i)) (hLU : ∀ᵐ ω ∂μ,∀ i,ω∈L i → ω∈U i)
    (B : Set (I→Bool)) :
    |μ.real (orderedFKEventWordSet L B)-μ.real (orderedFKEventWordSet U B)|≤
      ∑ i, (μ.real (U i)-μ.real (L i)) := by
  let D := ⋃ i,U i \ L i
  have hAgree (ω : Ω) (hω : ω∉D) (hw : ∀ i,ω∈L i → ω∈U i) : orderedFKEventWord L ω=orderedFKEventWord U ω := by
    funext i
    apply decide_eq_decide.mpr
    refine ⟨hw i,fun hU=>?_⟩
    by_contra hn
    exact hω (Set.mem_iUnion.mpr ⟨i,hU,hn⟩)
  have hIntro : orderedFKEventWordSet L B ≤ᵐ[μ] orderedFKEventWordSet U B∪D := by
    filter_upwards [hLU] with ω hω h
    by_cases hd : ω∈D
    · exact .inr hd
    · apply Or.inl
      change orderedFKEventWord U ω∈B
      rw [←hAgree ω hd hω]
      exact h
  have hIntro' : orderedFKEventWordSet U B ≤ᵐ[μ] orderedFKEventWordSet L B∪D := by
    filter_upwards [hLU] with ω hω h
    by_cases hd : ω∈D
    · exact .inr hd
    · apply Or.inl
      change orderedFKEventWord L ω∈B
      rw [hAgree ω hd hω]
      exact h
  have h1 := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hIntro)).trans
    (measureReal_union_le _ _)
  have h2 := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hIntro')).trans
    (measureReal_union_le _ _)
  change μ.real (orderedFKEventWordSet L B)≤μ.real (orderedFKEventWordSet U B)+μ.real D at h1
  change μ.real (orderedFKEventWordSet U B)≤μ.real (orderedFKEventWordSet L B)+μ.real D at h2
  have hD : μ.real D≤∑ i,(μ.real (U i)-μ.real (L i)) := by
    refine (measureReal_iUnion_fintype_le (μ:=μ) (fun i=>U i \ L i)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [measureReal_sdiff' (hL i)]
    have hN : U i∪L i =ᵐ[μ] U i := by
      filter_upwards [hLU] with ω hω
      apply propext
      exact ⟨fun h=>h.elim id (hω i),Or.inl⟩
    rw [measureReal_congr hN]
  exact (abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩).trans hD

theorem orderedFKEventWord_moving_tendsto (νs : ℕ→Measure Ω) (ν : Measure Ω)
    [∀ n,IsFiniteMeasure (νs n)] [IsFiniteMeasure ν]
    (L U : ℕ→I→Set Ω) (T : I→Set Ω) (B : Set (I→Bool))
    (hL : ∀ n i,MeasurableSet (L n i)) (hT : ∀ i,MeasurableSet (T i))
    (hTL : ∀ n,∀ᵐ ω ∂ν,∀ i,ω∈T i → ω∈U n i)
    (hLU : ∀ w,∀ᶠ n in atTop,∀ᵐ ω ∂(νs n),∀ i,ω∈L n i → ω∈U w i)
    (hOne : ∀ i,Tendsto (fun n=>(νs n).real (L n i)) atTop (𝓝 (ν.real (T i))))
    (hUp : ∀ w i,Tendsto (fun n=>(νs n).real (U w i)) atTop (𝓝 (ν.real (U w i))))
    (hTail : ∀ i,Tendsto (fun w=>ν.real (U w i)) atTop (𝓝 (ν.real (T i))))
    (hFix : ∀ w,Tendsto (fun n=>(νs n).real (orderedFKEventWordSet (U w) B)) atTop
      (𝓝 (ν.real (orderedFKEventWordSet (U w) B)))) :
    Tendsto (fun n=>(νs n).real (orderedFKEventWordSet (L n) B)) atTop
      (𝓝 (ν.real (orderedFKEventWordSet T B))) := by
  let e (w : ℕ) := ∑ i,(ν.real (U w i)-ν.real (T i))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_finsetSum (Finset.univ : Finset I) (fun i _=>
      (hTail i).sub (tendsto_const_nhds (x:=ν.real (T i)))))
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨w,hw⟩ := ((tendsto_order.mp he).2 (ε/4) (by linarith)).exists
  have hTailErr := orderedFKEventWord_error ν T (U w) hT (hTL w) B
  have hSum : Tendsto (fun n=>∑ i,((νs n).real (U w i)-(νs n).real (L n i))) atTop (𝓝 (e w)) := by
    exact tendsto_finsetSum (Finset.univ : Finset I) (fun i _=>(hUp w i).sub (hOne i))
  have hB := (tendsto_order.mp hSum).2 (ε/2) (by linarith)
  have hC := Metric.tendsto_nhds.1 (hFix w) (ε/4) (by linarith)
  apply eventually_atTop.mp
  filter_upwards [hLU w,hB,hC] with n hn hb hc
  have hE := orderedFKEventWord_error (νs n) (L n) (U w) (hL n) hn B
  have hTailErr' : |ν.real (orderedFKEventWordSet (U w) B)-ν.real (orderedFKEventWordSet T B)|<ε/4 := by
    rw [abs_sub_comm]
    exact hTailErr.trans_lt hw
  have hApprox : |(νs n).real (orderedFKEventWordSet (L n) B)-
    (νs n).real (orderedFKEventWordSet (U w) B)|<ε/2 := hE.trans_lt hb
  rw [Real.dist_eq] at hc ⊢
  calc
    _ ≤ |(νs n).real (orderedFKEventWordSet (L n) B)-(νs n).real (orderedFKEventWordSet (U w) B)| +
      |(νs n).real (orderedFKEventWordSet (U w) B)-ν.real (orderedFKEventWordSet (U w) B)| +
      |ν.real (orderedFKEventWordSet (U w) B)-ν.real (orderedFKEventWordSet T B)| :=
      (abs_sub_le _ (ν.real (orderedFKEventWordSet (U w) B)) _).trans
        (add_le_add_left (abs_sub_le _ ((νs n).real (orderedFKEventWordSet (U w) B)) _) _)
    _ < ε := by linarith only [hApprox,hc,hTailErr']

end TFIMCKG
