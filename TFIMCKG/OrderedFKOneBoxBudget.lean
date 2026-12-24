module
public import TFIMCKG.OrderedFKLocalGeometryStep
public import TFIMCKG.OrderedFiniteContourPeierls

/-! The only three local probability estimates that enter Section 3.6.
The two tested blocks share the same exterior condition and the same
FK law throughout their union bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X Ω : Type*} [Fintype Ω]

theorem orderedMeasured_condMass_finset_union_le (w : Ω→ℝ) (hw : ∀ ω,0≤w ω)
    {I : Type*} (S : Finset I) (P : I→Ω→Prop) (A : Ω→Prop)
    (hA : 0<orderedMeasuredEventMass w A) :
    orderedMeasuredCondMass w A (fun ω=>∃ i∈S,P i ω)≤
      ∑ i∈S,orderedMeasuredCondMass w A (P i) := by
  unfold orderedMeasuredCondMass
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hA.le
  apply le_trans _ (orderedMeasuredEventMass_finset_union_le w hw S (fun i ω=>P i ω∧A ω))
  exact orderedMeasuredEventMass_mono w hw (by
    rintro ω ⟨⟨i,hi,h⟩,ha⟩
    exact ⟨i,hi,h,ha⟩)

theorem orderedMeasured_condMass_mono (w : Ω→ℝ) (hw : ∀ ω,0≤w ω)
    (A : Ω→Prop) (hA : 0<orderedMeasuredEventMass w A) {P Q : Ω→Prop} (h : ∀ ω,P ω→Q ω) :
    orderedMeasuredCondMass w A P≤orderedMeasuredCondMass w A Q := by
  unfold orderedMeasuredCondMass
  exact div_le_div_of_nonneg_right
    (orderedMeasuredEventMass_mono w hw (fun ω h' =>⟨h ω h'.1,h'.2⟩)) hA.le

def orderedFKBlockLowCount (s d : E→V) (dist : V→V→ℕ) (R : Set V) (query : X→V)
    (r : ℕ) (S : Finset X) (M : ℝ) (w : E→Bool) : Prop :=
  ((S.filter (orderedFKBlockLocalArm s d dist w R query r)).card:ℝ)<M/2

def orderedFKBlockLongLoss (s d : E→V) (dist : V→V→ℕ) (R : Set V) (query : X→V)
    (r T : ℕ) (S : Finset X) (M : ℝ) (w : E→Bool) : Prop :=
  M/8<(((S.filter fun x => orderedFKBlockLocalArm s d dist w R query r x ∧
    ¬orderedFKBlockLocalArm s d dist w R query T x).card):ℝ)

def orderedFKBlockTwoArmFailure (s d : E→V) (dist : V→V→ℕ) (R : Set V) (center : V)
    (j : ℕ) (w : E→Bool) : Prop :=
  orderedFKRadialTwoArmFailure s d (dist center) (orderedAnnulusRegionMask s d (·∈R) w) j

theorem orderedFKBlockGeometry_bad_conditional_budget [Fintype E]
    (w : (E→Bool)→ℝ) (hw : ∀ z,0≤w z) (A : (E→Bool)→Prop)
    (hA : 0<orderedMeasuredEventMass w A)
    (s d : E→V) (dist : V→V→ℕ) (R : Set V) (query : X→V) (center : V)
    (r j T : ℕ) (blocks : Bool→Finset X) (M u v z : ℝ)
    (hu : orderedMeasuredCondMass w A (orderedFKBlockTwoArmFailure s d dist R center j)≤u)
    (hv : ∀ t,orderedMeasuredCondMass w A (orderedFKBlockLowCount s d dist R query r (blocks t) M)≤v)
    (hz : ∀ t,orderedMeasuredCondMass w A (orderedFKBlockLongLoss s d dist R query r T (blocks t) M)≤z) :
    orderedMeasuredCondMass w A
      (fun η=>¬orderedFKBlockGeometryGood s d dist η R query center r j T blocks M)≤u+2*v+2*z := by
  let P : Fin 5→(E→Bool)→Prop := ![
    orderedFKBlockTwoArmFailure s d dist R center j,
    orderedFKBlockLowCount s d dist R query r (blocks false) M,
    orderedFKBlockLowCount s d dist R query r (blocks true) M,
    orderedFKBlockLongLoss s d dist R query r T (blocks false) M,
    orderedFKBlockLongLoss s d dist R query r T (blocks true) M]
  have hC (η : E→Bool) (h : ¬orderedFKBlockGeometryGood s d dist η R query center r j T blocks M) :
      ∃ i∈(Finset.univ : Finset (Fin 5)),P i η := by
    by_cases hU : orderedFKBlockTwoArmFailure s d dist R center j η
    · exact ⟨0,by simp,hU⟩
    by_cases hV : ∃ t,orderedFKBlockLowCount s d dist R query r (blocks t) M η
    · obtain ⟨t,ht⟩ := hV
      cases t
      · exact ⟨1,by simp,ht⟩
      · exact ⟨2,by simp,ht⟩
    by_cases hZ : ∃ t,orderedFKBlockLongLoss s d dist R query r T (blocks t) M η
    · obtain ⟨t,ht⟩ := hZ
      cases t
      · exact ⟨3,by simp,ht⟩
      · exact ⟨4,by simp,ht⟩
    exact (h ⟨hU,fun t=>le_of_not_gt (fun hh=>hV ⟨t,hh⟩),
      fun t=>le_of_not_gt (fun hh=>hZ ⟨t,hh⟩)⟩).elim
  calc
    _ ≤ _ := orderedMeasured_condMass_mono w hw A hA hC
    _ ≤ ∑ i : Fin 5,orderedMeasuredCondMass w A (P i) :=
      orderedMeasured_condMass_finset_union_le w hw Finset.univ P A hA
    _ ≤ _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change orderedMeasuredCondMass w A (orderedFKBlockTwoArmFailure s d dist R center j) +
        (orderedMeasuredCondMass w A (orderedFKBlockLowCount s d dist R query r (blocks false) M) +
        (orderedMeasuredCondMass w A (orderedFKBlockLowCount s d dist R query r (blocks true) M) +
        (orderedMeasuredCondMass w A (orderedFKBlockLongLoss s d dist R query r T (blocks false) M) +
          orderedMeasuredCondMass w A (orderedFKBlockLongLoss s d dist R query r T (blocks true) M))))≤_
      linarith only [hu,hv false,hv true,hz false,hz true]

end TFIMCKG
