module
public import TFIMCKG.OrderedFKAmbientPartitionSqueeze
public import Mathlib.MeasureTheory.Measure.Real

/-! Positive connectivity moments determine the probabilities of
all exact finite partition-bit words by finite inclusion–exclusion.
The argument works for arbitrary measured finite families of queried
pairs; it never treats negative connection bits as increasing. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

variable {I Ω : Type}

def orderedFKBitPositive (E : I→Set Ω) (P : Finset I) : Set Ω :=
  {w | ∀ i∈P,w∈E i}

def orderedFKBitSigned (E : I→Set Ω) (P N : Finset I) : Set Ω :=
  orderedFKBitPositive E P \ ⋃ i : N,E i.val

theorem orderedFKBitPositive_measurable [MeasurableSpace Ω] (E : I→Set Ω)
    (hE : ∀ i,MeasurableSet (E i)) (P : Finset I) :
    MeasurableSet (orderedFKBitPositive E P) := by
  have h : orderedFKBitPositive E P=⋂ i : P,E i.val := by
    ext w
    simp [orderedFKBitPositive]
  rw [h]
  exact MeasurableSet.iInter (fun i=>hE i.val)

theorem orderedFKBitSigned_measurable [MeasurableSpace Ω] (E : I→Set Ω)
    (hE : ∀ i,MeasurableSet (E i)) (P N : Finset I) :
    MeasurableSet (orderedFKBitSigned E P N) :=
  (orderedFKBitPositive_measurable E hE P).diff (MeasurableSet.iUnion fun i=>hE i.val)

private theorem orderedFKBitSigned_insert (E : I→Set Ω) (P N : Finset I) (i : I) :
    orderedFKBitSigned E P (insert i N)=
      orderedFKBitSigned E P N \ orderedFKBitSigned E (insert i P) N := by
  ext w
  simp only [orderedFKBitSigned,orderedFKBitPositive,Set.mem_diff,Set.mem_setOf_eq,Set.mem_iUnion,
    Subtype.exists,Finset.mem_insert,forall_eq_or_imp]
  constructor
  · rintro ⟨hP,hN⟩
    refine ⟨⟨hP,?_⟩,?_⟩
    · rintro ⟨j,hj,he⟩
      exact hN ⟨j,Or.inr hj,he⟩
    · intro h
      exact hN ⟨i,Or.inl rfl,h.1.1⟩
  · rintro ⟨⟨hP,hN⟩,hBad⟩
    refine ⟨hP,?_⟩
    rintro ⟨j,hj,he⟩
    rcases hj with rfl|hj
    · exact hBad ⟨⟨he,hP⟩,hN⟩
    · exact hN ⟨j,hj,he⟩

private theorem orderedFKBitSigned_insert_subset (E : I→Set Ω) (P N : Finset I) (i : I) :
    orderedFKBitSigned E (insert i P) N⊆orderedFKBitSigned E P N := by
  intro w hw
  exact ⟨fun j hj=>hw.1 j (Finset.mem_insert_of_mem hj),hw.2⟩

theorem orderedFKFiniteWord_tendsto_of_positive [MeasurableSpace Ω]
    (E : ℕ→I→Set Ω) (F : I→Set Ω)
    (ν : ℕ→Measure Ω) (μ : Measure Ω)
    [∀ R,IsProbabilityMeasure (ν R)] [IsProbabilityMeasure μ]
    (hE : ∀ R i,MeasurableSet (E R i)) (hF : ∀ i,MeasurableSet (F i))
    (hConv : ∀ P : Finset I,Tendsto (fun R=>(ν R).real (orderedFKBitPositive (E R) P)) atTop
      (𝓝 (μ.real (orderedFKBitPositive F P)))) (P N : Finset I) :
    Tendsto (fun R=>(ν R).real (orderedFKBitSigned (E R) P N)) atTop
      (𝓝 (μ.real (orderedFKBitSigned F P N))) := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    simpa [orderedFKBitSigned] using hConv P
  | @insert i N _ ih =>
    have hReal (η : Measure Ω) [IsProbabilityMeasure η] (G : I→Set Ω)
        (hm : ∀ j,MeasurableSet (G j)) :
        η.real (orderedFKBitSigned G P (insert i N)) =
          η.real (orderedFKBitSigned G P N)-η.real (orderedFKBitSigned G (insert i P) N) := by
      rw [orderedFKBitSigned_insert]
      exact measureReal_sdiff (orderedFKBitSigned_insert_subset G P N i)
        (orderedFKBitSigned_measurable G hm (insert i P) N)
    simp_rw [hReal _ _ (hE _)]
    rw [hReal _ _ hF]
    exact (ih P).sub (ih (insert i P))

def orderedFKPartitionWord (E : I→Set Ω) (S : Finset I) (b : I→Bool) : Set Ω :=
  {w | ∀ i∈S,(w∈E i ↔ b i=true)}

theorem orderedFKPartitionWord_eq_signed (E : I→Set Ω) (S : Finset I) (b : I→Bool) :
    orderedFKPartitionWord E S b =
      orderedFKBitSigned E (S.filter fun i=>b i=true) (S.filter fun i=>b i=false) := by
  ext w
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      exact (h i hi).2 hb
    · intro hm
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
      obtain ⟨hiS,hiB⟩ := Finset.mem_filter.mp i.property
      have := (h i.val hiS).1 hi
      simp [hiB] at this
  · intro h i hi
    cases hb : b i
    · refine ⟨fun hE=>?_,by simp⟩
      exact (h.2 (Set.mem_iUnion.mpr ⟨⟨i,Finset.mem_filter.mpr ⟨hi,hb⟩⟩,hE⟩)).elim
    · exact ⟨fun _=>rfl,fun _=>h.1 i (Finset.mem_filter.mpr ⟨hi,hb⟩)⟩

theorem orderedFKAmbientPartitionWord_fullBox_tendsto
    (ν : ℕ→Measure OrderedFKAmbientDyadicCode) (μ : Measure OrderedFKAmbientDyadicCode)
    [∀ R,IsProbabilityMeasure (ν R)] [IsProbabilityMeasure μ]
    (p q : I→OrderedContinuumFKPoint)
    (hPos : ∀ P : Finset I,
      Tendsto (fun R=>(ν R).real (orderedFKAmbientInsideJoint R P p q)) atTop
        (𝓝 (μ.real (orderedFKAmbientReachedJoint P p q)))) (S : Finset I) (b : I→Bool) :
    Tendsto (fun R=>(ν R).real (orderedFKPartitionWord
      (fun i=>orderedFKAmbientInsideConnection R (p i) (q i)) S b)) atTop
      (𝓝 (μ.real (orderedFKPartitionWord (fun i=>
        orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (q i)) S b))) := by
  simp_rw [orderedFKPartitionWord_eq_signed]
  exact orderedFKFiniteWord_tendsto_of_positive
    (fun R i=>orderedFKAmbientInsideConnection R (p i) (q i))
    (fun i=>orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (q i))
    ν μ
    (fun R i=>orderedFKAmbientInsideConnection_measurable R (p i) (q i))
    (fun i=>MeasurableSet.iUnion (fun R=>orderedFKAmbientInsideConnection_measurable R (p i) (q i)))
    hPos _ _

end TFIMCKG
