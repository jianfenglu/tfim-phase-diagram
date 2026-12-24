module
public import TFIMCKG.OrderedSeparatedClusterAlarm
public import TFIMCKG.OrderedFKTwoBlockColors

/-! Separated neighboring-edge cost in the normalized original
finite Edwards--Sokal law. Good geometry specifies the physical
dominant and competitor occupancies and internal small clusters. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X I : Type*} [Fintype V] [Fintype E]

def orderedFKMeasuredEdgeClosed (blocks : I→Bool→Finset X) (query : X→V)
    (i : I) (z : V→Bool) : Prop :=
  ¬∃ k : Bool, ∀ t,orderedBlockSpinLabels (blocks i) (fun x=>z (query x)) t=some k

def orderedFKNormalizedGeometry (s d : E→V) (J : E→ℝ) (w : E→Bool) : ℝ :=
  fkFreeBondMarginal s d J w / fkFreePartition s d J

def orderedFKNormalizedJointClosed (s d : E→V) (J : E→ℝ)
    (blocks : I→Bool→Finset X) (query : X→V) (T : Finset I) : ℝ :=
  (∑ w,orderedFKClusterBadSpinMass s d J w (fun z=>∀ i∈T,orderedFKMeasuredEdgeClosed blocks query i z)) /
    fkFreePartition s d J

theorem orderedFKNormalizedJointClosed_eq_geometry (s d : E→V) (J : E→ℝ)
    (blocks : I→Bool→Finset X) (query : X→V) (T : Finset I) :
    orderedFKNormalizedJointClosed s d J blocks query T =
      ∑ w,orderedFKNormalizedGeometry s d J w*
        orderedClusterColorMass (fun c : Quotient (fkClusterSetoid s d w)→Bool =>
          ∀ i∈T,orderedFKMeasuredEdgeClosed blocks query i (fun x=>c (Quotient.mk _ x))) := by
  unfold orderedFKNormalizedJointClosed orderedFKNormalizedGeometry
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [orderedFKClusterBadSpinMass_eq_colorMass]
  ring

theorem orderedFKSeparatedWaveCost (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (blocks : I→Bool→Finset X) (query : X→V) (T : Finset I)
    (Bad : I→(E→Bool)→Prop) (q a B D : ℝ) (ha : 0≤a) (hD : 0<D)
    (small : ∀ w : E→Bool,I→Quotient (fkClusterSetoid s d w)→Prop)
    (hGeom : ∀ S⊆T,orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J)
      (fun w=>∀ i∈S,Bad i w)≤q^S.card)
    (hGood : ∀ w i,i∈T→ ¬Bad i w →
      let c := fun x : X=>Quotient.mk (fkClusterSetoid s d w) (query x)
      (∃ W, ¬small w i W ∧
        (∀ t,B+a≤orderedBlockClusterOccupancy (blocks i t) c W) ∧
        (∀ t,(∑ k,orderedCompetitorFiberWeight (blocks i t) c W (small w i) k)≤B)) ∧
      (∀ t,(∑ k,(orderedSmallFiberWeight (blocks i t) c (small w i) k)^2)≤D))
    (hInternal : ∀ w i,i∈T→ ∀ j∈T,i≠j→ ¬Bad i w→ ¬Bad j w →
      let c := fun x : X=>Quotient.mk (fkClusterSetoid s d w) (query x)
      Disjoint (orderedSmallAlarmSupport (blocks i) c (small w i))
        (orderedSmallAlarmSupport (blocks j) c (small w j))) :
    orderedFKNormalizedJointClosed s d J blocks query T≤
      (q+4*Real.exp (-a^2/(2*D)))^T.card := by
  rw [orderedFKNormalizedJointClosed_eq_geometry]
  apply orderedGeomColor_separated_closed_cost (Bad := Bad) (T := T)
  · intro w
    exact div_nonneg (fkFreeBondMarginal_nonneg s d J hJ w) (fkFreePartition_pos s d J hJ).le
  · positivity
  · intro w
    let C := Quotient (fkClusterSetoid s d w)
    let c (x : X) : C := Quotient.mk _ (query x)
    let alarm (i : I) := orderedSmallClusterAlarm (blocks i) c (small w i) a
    let support (i : I) := orderedSmallAlarmSupport (blocks i) c (small w i)
    apply orderedSeparated_alarm_paid (Alarm := alarm) (S := support)
    · positivity
    · intro i _ _
      exact orderedSmallAlarm_local (blocks i) c (small w i) a
    · exact hInternal w
    · intro i hi hb col hc
      obtain ⟨⟨W,hW,hBig,hComp⟩,_⟩ := hGood w i hi hb
      exact orderedSmallAlarm_contains_closed (blocks i) c W (small w i) hW a B hBig hComp col hc
    · intro i hi hb
      exact orderedSmallAlarm_mass (blocks i) c (small w i) a D ha hD (hGood w i hi hb).2
  · exact hGeom

end TFIMCKG
