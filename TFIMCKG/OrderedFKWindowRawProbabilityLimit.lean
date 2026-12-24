module
public import TFIMCKG.OrderedFKWindowRawMarkProjection

/-! The fixed-window code theorem now transports to the largest-box
normalized marked sample with literal local restriction. No measured
outside shortcut is in the target intrinsic path events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology NNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

def orderedFKWindowRawProbability (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (e : E⊕V↪(OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))) : ℝ :=
  (orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
      (fun _=>K) (fun _=>hK) g hg).real
    {w|orderedFKWindowJoint_circle s d Q S A (orderedFKWindowRawSublist e w)}

theorem orderedFKWindowRawProbability_eq_code (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag)
    (e : E⊕V↪(OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)))
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (hfit : ∀ a,orderedFKCenteredTag R (e a)=f a) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedFKWindowCodeEvent s d Q S A f)=
      orderedFKWindowRawProbability R K g hK hg s d Q S A e := by
  let ν := orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg
  let B := orderedFKWindowCodeEvent s d Q S A f
  let F := orderedFKAmbientDyadicReadout R
  have hB : MeasurableSet B := orderedFKWindowCodeEvent_measurable s d Q S A f
  change (ν.map F).real B=_
  rw [measureReal_def,Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) hB]
  unfold orderedFKWindowRawProbability
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [orderedFKWindowCodeEvent_registered_finite_ae R K g hK hg s d Q hQ S A f e hf hfit]
    with w hw
  exact propext hw

theorem orderedFKWindowRawProbability_tendsto_fitted (R₀ : ℕ) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (f : E⊕V→OrderedFKAmbientTag)
    (e : ∀ R, R₀≤R → E⊕V↪(OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)))
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (hfit : ∀ R h a,orderedFKCenteredTag R (e R h a)=f a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) :
    Tendsto (fun R=>if h : R₀≤R then orderedFKWindowRawProbability R K g hK hg s d Q S A (e R h) else 0)
      atTop (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKWindowCodeEvent s d Q S A f))) := by
  have H := orderedFKWindowJoint_ambient_tendsto K g hK hg s d Q hQ S A f hf μ hμ hSupp
  apply H.congr'
  filter_upwards [eventually_ge_atTop R₀] with R h
  rw [dite_eq_left h]
  exact orderedFKWindowRawProbability_eq_code R K g hK hg s d Q hQ S A f (e R h) hf (hfit R h)

end TFIMCKG
