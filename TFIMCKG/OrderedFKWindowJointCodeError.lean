module
public import TFIMCKG.OrderedFKWindowDecodedSample
public import TFIMCKG.OrderedFKAmbientFiniteDecodedMoments

/-! Uniform native fixed-window approximation under any actual decoded
code law satisfying the physical first and two-cell estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical BigOperators NNReal ENNReal Topology

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

def orderedFKWindowCodeEvent (s d : E→V) (Q : Finset ℝ) (S : Finset I)
    (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag) : Set OrderedFKAmbientDyadicCode :=
  {C | orderedFKWindowJoint_eventual s d Q S A (orderedFKDyadicRestrict f C)}

def orderedFKWindowCodeGridEvent (s d : E→V) (Q : Finset ℝ) (S : Finset I)
    (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) : Set OrderedFKAmbientDyadicCode :=
  {C | orderedFKWindowJoint_dyadic s d Q S A (orderedFKDyadicRestrict f C) n}

theorem orderedFKWindowCodeEvent_measurable (s d : E→V) (Q : Finset ℝ) (S : Finset I)
    (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag) :
    MeasurableSet (orderedFKWindowCodeEvent s d Q S A f) := by
  have h : Measurable (orderedFKDyadicRestrict f) := Measurable.of_eval
    (fun x=>measurable_pi_apply (f x.1,x.2))
  exact h (orderedFKWindowJoint_eventual_measurable s d Q S A)

theorem orderedFKWindowJoint_code_probability_error (s d : E→V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (r : OrderedFKAmbientTag→ℝ≥0) (hM : OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath μ r)
    (hS : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) (n : ℕ)
    (hSep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n)) :
    |μ.real (orderedFKWindowCodeEvent s d Q S A f)-μ.real (orderedFKWindowCodeGridEvent s d Q S A f n)|≤
      (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal * ((2:ℝ)^n)⁻¹ := by
  let T := orderedFKWindowTagSet f
  let D := orderedFKWindowQueryCells Q n
  let W := orderedFKWindowBadMesh orderedFKAmbientIsDeath T D n
  let Awhole := orderedFKWindowCodeEvent s d Q S A f
  let Agrid := orderedFKWindowCodeGridEvent s d Q S A f n
  have ha : Awhole ≤ᵐ[μ] Agrid ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowJoint_dyadic_eq_eventual_on_goodMesh s d Q hQ C hc f hf n
        hSep hLast hW S A).2 h)
  have hb : Agrid ≤ᵐ[μ] Awhole ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowJoint_dyadic_eq_eventual_on_goodMesh s d Q hQ C hc f hf n
        hSep hLast hW S A).1 h)
  have hle₁ : μ.real Awhole≤μ.real Agrid+μ.real W :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ha)).trans (measureReal_union_le _ _)
  have hle₂ : μ.real Agrid≤μ.real Awhole+μ.real W :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hb)).trans (measureReal_union_le _ _)
  have hW : μ.real W≤(orderedFKWindowBadMeshConstant r T (Q.card+2)).toReal * ((2:ℝ)^n)⁻¹ := by
    have h := orderedFKWindowBadMesh_measure_le orderedFKAmbientIsDeath μ r hM T D n (Q.card+2)
      (orderedFKWindowQueryCells_card_le Q n)
    have ht := ENNReal.mul_ne_top (orderedFKWindowBadMeshConstant_ne_top r T (Q.card+2))
      (orderedFKDyadicMassWidth_ne_top n)
    simpa only [ENNReal.toReal_mul,orderedFKDyadicMassWidth_toReal,measureReal_def] using
      ENNReal.toReal_mono ht h
  apply (abs_le.mpr ⟨?_,?_⟩).trans hW
  · linarith only [hle₂]
  · linarith only [hle₁]

end TFIMCKG
