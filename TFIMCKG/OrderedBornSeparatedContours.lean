module
public import TFIMCKG.OrderedFiniteWavePeierls
public import TFIMCKG.OrderedMeasuredCountedPeierls

/-! The contour argument only needs unconditional separated *joint*
closed-edge bounds. It does not condition the measured sign of one
edge on the measured signs of other edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

theorem orderedMeasured_contour_cost_of_sep_joint {Ω E : Type*} [Fintype Ω]
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (Closed : E→Ω→Prop) (Conf : E→Finset E)
    (H : ℕ) (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (hSelf : ∀ e,e∈Conf e) (hSym : ∀ e f,e∈Conf f↔f∈Conf e) (hCard : ∀ e,(Conf e).card≤H)
    (hSepJoint : ∀ T : Finset E,(∀ e∈T,∀ f∈T,e≠f→ f∉Conf e) →
      orderedMeasuredEventMass w (fun ω=>∀ e∈T,Closed e ω)≤(q^H)^T.card)
    (C : Finset E) : orderedMeasuredEventMass w (fun ω=>∀ e∈C,Closed e ω)≤q^C.card := by
  obtain ⟨T,hT,hSep,hCount⟩ := orderedGreedy_conflict_free Conf H hSelf hSym hCard C
  calc
    _ ≤ orderedMeasuredEventMass w (fun ω=>∀ e∈T,Closed e ω) :=
      orderedMeasuredEventMass_mono w hw (fun _ h e he=>h e (hT he))
    _ ≤ (q^H)^T.card := hSepJoint T hSep
    _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_of_le_one hq hq₁ hCount

theorem orderedBorn_event_from_wave_upper (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (P : SpinConfig (Site L)→Prop) (δ : ℝ)
    (h : ∀ᶠ M : ℕ in atTop,orderedFiniteWaveEventMass L b K g M P≤δ) :
    orderedMeasuredEventMass (orderedPhysicalBornWeight L b K g) P≤δ :=
  le_of_tendsto_of_tendsto (orderedFiniteWaveEventMass_tendsto L b K g hg P) tendsto_const_nhds h

end TFIMCKG
