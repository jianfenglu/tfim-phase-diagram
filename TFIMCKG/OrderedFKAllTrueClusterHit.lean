module
public import TFIMCKG.OrderedPoissonPinnedWeights
public import TFIMCKG.OrderedFKDomainEvent

/-! Finite free Edwards–Sokal: a marked collection is all plus
with conditional probability 2^{-number of hit FK clusters}. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type}

def OrderedFKHitCluster (s d : E→V) (ω : E→Bool) (P : Set V) :=
  {q : Quotient (fkClusterSetoid s d ω) // ∃ x∈P,Quotient.mk _ x=q}

def orderedFKAllTrueColorProbability (s d : E→V) (ω : E→Bool) (P : Set V) : ℝ :=
  ((2:ℝ)⁻¹)^Nat.card (OrderedFKHitCluster s d ω P)

theorem orderedFKHitCluster_card_add_unpinned [Fintype V]
    (s d : E→V) (ω : E→Bool) (P : Set V) :
    Nat.card (OrderedFKHitCluster s d ω P)+Nat.card (fkUnpinnedCluster s d ω P) =
      Nat.card (Quotient (fkClusterSetoid s d ω)) := by
  let Q := Quotient (fkClusterSetoid s d ω)
  let T : Q→Prop := fun q=>∃ x∈P,Quotient.mk (fkClusterSetoid s d ω) x=q
  have h (q : Q) : (¬ T q) ↔ ∀ x∈P,Quotient.mk (fkClusterSetoid s d ω) x≠q := by
    simp [T,not_exists,not_and]
  let e : ({q : Q // T q} ⊕ fkUnpinnedCluster s d ω P) ≃ Q :=
    (Equiv.sumCongr (Equiv.refl {q : Q // T q}) (Equiv.subtypeEquiv (Equiv.refl Q)
      (fun q => (h q).symm))).trans (Equiv.sumCompl T)
  let _ : Finite (OrderedFKHitCluster s d ω P) := by unfold OrderedFKHitCluster; infer_instance
  let _ : Finite (fkUnpinnedCluster s d ω P) := by unfold fkUnpinnedCluster; infer_instance
  rw [←Nat.card_sum]
  exact Nat.card_congr e

theorem orderedFKHitCluster_card_mono [Fintype V]
    (s d : E→V) (ω ω' : E→Bool) (hω : ω≤ω') (P : Set V) :
    Nat.card (OrderedFKHitCluster s d ω' P)≤Nat.card (OrderedFKHitCluster s d ω P) := by
  let Q := Quotient (fkClusterSetoid s d ω)
  let Q' := Quotient (fkClusterSetoid s d ω')
  have hConn {x y : V} (h : fkIntrinsicConnected s d ω x y) :
      fkIntrinsicConnected s d ω' x y :=
    fkIntrinsicConnected_mono hω h
  let p : Q→Q' := Quotient.map id (fun _ _ h=>hConn h)
  let π : OrderedFKHitCluster s d ω P→OrderedFKHitCluster s d ω' P := fun q=>
    ⟨p q.1,by
      obtain ⟨x,hx,hq⟩ := q.2
      exact ⟨x,hx,congrArg p hq⟩⟩
  have hs : Function.Surjective π := by
    rintro ⟨q,hq⟩
    obtain ⟨x,hx,rfl⟩ := hq
    exact ⟨⟨Quotient.mk _ x,⟨x,hx,rfl⟩⟩,rfl⟩
  let _ : Finite (OrderedFKHitCluster s d ω P) := by unfold OrderedFKHitCluster; infer_instance
  exact Nat.card_le_card_of_surjective π hs

theorem orderedFKAllTrueColorProbability_monotone [Fintype V]
    (s d : E→V) (P : Set V) :
    Monotone (fun ω=>orderedFKAllTrueColorProbability s d ω P) := by
  intro ω ω' hω
  unfold orderedFKAllTrueColorProbability
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (orderedFKHitCluster_card_mono s d ω ω' hω P)

theorem orderedFKAllTrue_weight [Fintype V] [Fintype E]
    (s d : E→V) (J : E→ℝ) (ω : E→Bool) (P : Finset V) :
    fkPinnedBondWeight s d P ∅ J true ω =
      fkFreeBondMarginal s d J ω * orderedFKAllTrueColorProbability s d ω (P : Set V) := by
  rw [fkPinnedBondWeight_plus_eq_unpinned_count]
  have hFree : fkFreeBondMarginal s d J ω =
      (2:ℝ)^Nat.card (Quotient (fkClusterSetoid s d ω)) * fkBondWeight J ω := by
    change (∑ a : V→Bool,fkJointWeight s d J ω a)=_
    rw [Nat.card_eq_fintype_card]
    exact fkFreeBondWeight_eq_two_pow_clusters s d J ω
  rw [hFree,orderedFKAllTrueColorProbability]
  simp only [Finset.coe_empty,Set.union_empty]
  rw [←orderedFKHitCluster_card_add_unpinned s d ω (P : Set V),pow_add,inv_pow]
  field_simp

theorem orderedFKFreeAverage_allTrue_eq [Fintype V] [Fintype E]
    (s d : E→V) (J : E→ℝ) (P : Finset V) :
    (∑ a : V→Bool,(if ∀ x∈P,a x=true then 1 else 0)*fkSpinWeight s d J a) /
      (∑ a : V→Bool,fkSpinWeight s d J a) =
    fkFreeAverage s d J (fun ω=>orderedFKAllTrueColorProbability s d ω (P : Set V)) := by
  rw [fkSpinExpectation_eq_joint]
  unfold fkFreeAverage fkFreePartition
  rw [Finset.sum_comm (f:=fun a ω=> (if ∀ x∈P,a x=true then 1 else 0)*fkJointWeight s d J ω a),
    Finset.sum_comm (f:=fun a ω=>fkJointWeight s d J ω a)]
  apply congrArg₂ (·/·)
  · apply Finset.sum_congr rfl
    intro ω _
    rw [←orderedFKAllTrue_weight s d J ω P]
    unfold fkPinnedBondWeight
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : ∀ x∈P,a x=true
    · have hp : fkPins P ∅ true a := ⟨h,by simp⟩
      rw [ite_eq_left h,ite_eq_left hp,one_mul]
    · have hp : ¬fkPins P ∅ true a := fun hp=>h hp.1
      rw [ite_eq_right h,ite_eq_right hp,zero_mul]
  · rfl

end TFIMCKG
