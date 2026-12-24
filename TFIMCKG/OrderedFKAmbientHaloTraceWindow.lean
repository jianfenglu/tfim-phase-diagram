module
public import TFIMCKG.OrderedFKAmbientHaloNativePair

/-! Joint fixed-window probabilities of the actual wall flags and
wired pairs (intrinsic pair or two hits). This includes arbitrary
mixed positive/negative patterns and the final deterministic mask. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {I : Type} [Fintype I]

abbrev OrderedFKHaloTraceIndex (I : Type) := (I×I)⊕I

def orderedFKAmbientHaloTraceFamily (r : ℕ) (p : I→OrderedContinuumFKPoint)
    (x : I→Site (2*r+1)) : OrderedFKHaloTraceIndex I→Set OrderedFKAmbientDyadicCode
  | .inl (i,j)=>orderedFKAmbientHaloUpperPair r (p i) (p j) (x i) (x j)
  | .inr i=>orderedFKAmbientHaloFixedHit r (x i) (p i).2.val

def orderedFKHaloWireBits (b : OrderedFKHaloTraceIndex I→Bool) :
    OrderedFKHaloTraceIndex I→Bool
  | .inl (i,j)=>b (.inl (i,j)) || (b (.inr i) && b (.inr j))
  | .inr i=>b (.inr i)

omit [Fintype I] in
theorem orderedFKAmbientHaloTraceFamily_measurable (r : ℕ) (p : I→OrderedContinuumFKPoint)
    (x : I→Site (2*r+1)) (i : OrderedFKHaloTraceIndex I) :
    MeasurableSet (orderedFKAmbientHaloTraceFamily r p x i) := by
  rcases i with ⟨i,j⟩|i
  · exact orderedFKAmbientHaloUpperPair_measurable _ _ _ _ _
  · exact orderedFKAmbientHaloFixedHit_measurable _ _ _

theorem ordered_BG_fixedHaloTraceWord_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (r : ℕ) (p : I→OrderedContinuumFKPoint) (x : I→Site (2*r+1))
    (hx : ∀ i,orderedCenteredPhysicalSite r (x i)=(p i).1)
    (B : Set (OrderedFKHaloTraceIndex I→Bool)) :
    Tendsto (fun m=>(orderedFKAmbientWiredShellDyadicLaw m K hK g hg).real
      (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily r p x) B)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily r p x) B))) := by
  let R := r+1
  let f := orderedFKCenteredTag R
  let P := orderedCenteredHaloPinned r R
  let Q := (Finset.univ : Finset I).image (fun i=>(p i).2.val)
  let X (i : I) : CircleGraphQuery (Site (2*R+1)) Q :=
    (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x i)),
      ⟨(p i).2.val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  let A (i : OrderedFKHaloTraceIndex I) :
      OrderedFKWindowMixedAtom (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) Q :=
    match i with
    | .inl (i,j)=>.inl (.pair (X i) (X j))
    | .inr i=>.inr (X i,P)
  let E (i : OrderedFKHaloTraceIndex I) := orderedFKWindowMixedAtom_event
    orderedRectBondSrc orderedRectBondDst Q f (A i)
  have hQ (t : ℝ) (ht : t∈Q) : t∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (p i).2.property
  have hf (z : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
      orderedFKAmbientIsDeath (f z)=orderedFKTagIsDeath z := by cases z <;> rfl
  have hX (i : I) : orderedCenteredPhysicalSite R (X i).1=(p i).1 :=
    (orderedCenteredDLR_innerPhysical (Nat.lt_succ_self r) (x i)).trans (hx i)
  have hE (i j : I) : E (.inl (i,j))=orderedFKAmbientInsideConnection R (p i) (p j) := by
    rw [orderedFKAmbientInsideConnection_eq_registered _ _ _ _ _ (hX i) (hX j)]
    ext C
    simp only [E,orderedFKWindowMixedAtom_event,orderedFKWindowMixedAtom_grid,orderedFKWindowMixedAtom_mesh,
      A,orderedFKWindowAtom_mesh,Set.mem_ofPred_eq,meshCircleQueries,decide_eq_true_eq,
      orderedFKDyadicCodeEventuallyConnected]
    rfl
  have hG (i : I) : E (.inr i)=orderedFKAmbientHaloFixedHit r (x i) (p i).2.val := rfl
  have hWord (C : OrderedFKAmbientDyadicCode) :
      orderedFKEventWord (orderedFKAmbientHaloTraceFamily r p x) C=
        orderedFKHaloWireBits (orderedFKEventWord E C) := by
    funext i
    rcases i with ⟨i,j⟩|i
    · simp only [orderedFKEventWord,orderedFKAmbientHaloTraceFamily,orderedFKAmbientHaloUpperPair,
        orderedFKHaloWireBits,hE,hG]
      by_cases h1 : C∈orderedFKAmbientInsideConnection R (p i) (p j) <;>
        by_cases h2 : C∈orderedFKAmbientHaloFixedHit r (x i) (p i).2.val <;>
        by_cases h3 : C∈orderedFKAmbientHaloFixedHit r (x j) (p j).2.val <;>
        simp [R,h1,h2,h3] at *
    · simp only [orderedFKEventWord,orderedFKAmbientHaloTraceFamily,orderedFKHaloWireBits,hG]
      rfl
  have hSet : orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily r p x) B =
      orderedFKEventWordSet E (orderedFKHaloWireBits⁻¹' B) := by
    ext C
    change orderedFKEventWord _ C∈B ↔ orderedFKHaloWireBits (orderedFKEventWord E C)∈B
    rw [hWord]
  rw [hSet]
  exact orderedFKWindowMixedWord_wiredAmbient_tendsto K g hK hg orderedRectBondSrc orderedRectBondDst
    Q hQ A (orderedFKHaloWireBits⁻¹' B) f hf ν hBG

end TFIMCKG
