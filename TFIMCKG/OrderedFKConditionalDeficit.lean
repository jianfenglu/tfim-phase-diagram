module
public import TFIMCKG.OrderedFKShortCountLaplace
public import TFIMCKG.OrderedFKOneBoxBudget
public import TFIMCKG.OrderedDyadicArmComparison

/-! Within the same exterior posterior, sum genuine short-to-long
arm deficits before applying Markov. A dyadic failure cannot be
charged to a different surrounding comparison box or law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators

variable {Ω X V E : Type*} [Fintype Ω]

theorem orderedFKConditionalDeficit_bound
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (A : Ω→Prop)
    (P Q : X→Ω→Prop) (S : Finset X) (τ ε : ℝ) (hτ : 0<τ) (hε : 0≤ε)
    (hloss : ∀ x∈S,orderedMeasuredCondMass w A (fun η=>P x η ∧ ¬Q x η)≤ε) :
    orderedMeasuredCondMass w A
        (fun η=>τ<orderedFKCount S (fun x ω=>P x ω ∧ ¬Q x ω) η)≤(S.card:ℝ)*ε/τ := by
  let W := orderedFKConditionalAtoms w A
  have hW : ∀ x,0≤W x := orderedFKConditionalAtoms_nonneg w hw A
  rw [←orderedFKConditionalAtoms_event w A]
  have hEq (R : Ω→Prop) : (∑ ω,W ω*orderedArmFailureIndicator (R ω))=
      orderedMeasuredEventMass W R := by
    unfold orderedMeasuredEventMass orderedArmFailureIndicator
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : R ω <;> simp [h]
  have h := orderedArm_longDeficit_markov W hW P Q S τ ε hτ hε (fun x hx=>by
    rw [hEq,orderedFKConditionalAtoms_event]
    exact hloss x hx)
  rw [hEq] at h
  simpa only [orderedFKCount_eq_indicator] using h

theorem orderedFKConditionalDeficit_of_dyadic
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (A : Ω→Prop)
    (s d : E→V) (r : V→ℕ) (a : Ω→E→Bool) (u : V)
    (hNear : ∀ e,r (s e)≤r (d e)+1 ∧ r (d e)≤r (s e)+1) (hu : r u=0)
    (collar : ℕ→ℕ) (r₀ T p : ℕ) (hr : 0<r₀) (hT : r₀≤T) (hp : 1≤p)
    (U C c : ℝ) (hU : 0≤U) (hC : 0≤C) (hc : 0<c)
    (hFit : ∀ j,r₀≤j→ j<T→ j≤collar j)
    (hUnique : ∀ j,r₀≤j→ j<T→
      orderedMeasuredCondMass w A (fun η=>orderedFKRadialTwoArmFailure s d r
        (orderedAnnulusRegionMask s d (fun v=>r v≤collar j) (a η)) j)≤U/(j:ℝ)^p)
    (hFace : ∀ j,r₀≤j→ j<T→
      orderedMeasuredCondMass w A (fun η=>¬orderedFKRadialLongFace s d r (a η) j)≤C*Real.exp (-c*(j:ℝ))) :
    orderedMeasuredCondMass w A (fun η=>orderedFKRadialArm s d r (a η) u r₀ ∧
      ¬orderedFKRadialArm s d r (a η) u T)≤2*(U+C*(p.factorial:ℝ)/c^p)/(r₀:ℝ)^p := by
  let W := orderedFKConditionalAtoms w A
  let μ := orderedFKAtomicMeasure W
  have hW : ∀ x,0≤W x := orderedFKConditionalAtoms_nonneg w hw A
  have hm (B : Ω→Prop) : μ.real {η | B η}=orderedMeasuredCondMass w A B :=
    (orderedFKAtomic_real W hW B).trans (orderedFKConditionalAtoms_event w A B)
  letI : IsFiniteMeasure μ := ⟨by
    change orderedFKAtomicMeasure W Set.univ < ⊤
    rw [show (Set.univ : Set Ω)={η | True} by ext; simp,orderedFKAtomic_apply W hW]
    exact ENNReal.ofReal_lt_top⟩
  have h := orderedFKRadialArm_measure_compare μ s d r hNear a u hu collar
    r₀ T p hr hT hp U C c hU hC hc hFit
    (fun j hj hT=>by rw [hm]; exact hUnique j hj hT)
    (fun j hj hT=>by rw [hm]; exact hFace j hj hT)
  have he :
      {η | orderedFKRadialArm s d r (a η) u r₀} \ {η | orderedFKRadialArm s d r (a η) u T} =
        {η | orderedFKRadialArm s d r (a η) u r₀ ∧ ¬orderedFKRadialArm s d r (a η) u T} := rfl
  rwa [he,hm] at h

end TFIMCKG
