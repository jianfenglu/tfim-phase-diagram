module
public import TFIMCKG.OrderedCylinderLimitCovariance
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Sequential monotone closure of increasing cylinder events.
Association is closed one argument at a time, using actual finite
probability limits for both the event and its intersection. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology ENNReal

variable {I : Type}

def OrderedIncreasingCylinder (A : Set (I→Bool)) : Prop :=
  ∃ S : Finset I,∃ B : Set (S→Bool),IsUpperSet B ∧ A=S.restrict ⁻¹' B

inductive OrderedIncreasingEvent {I : Type} : Set (I→Bool) → Prop
  | atom {A : Set (I→Bool)} : OrderedIncreasingCylinder A → OrderedIncreasingEvent A
  | fromBelow {A : ℕ→Set (I→Bool)} :
      Monotone A → (∀ n : ℕ,OrderedIncreasingEvent (I:=I) (A n)) → OrderedIncreasingEvent (⋃ n,A n)
  | fromAbove {A : ℕ→Set (I→Bool)} :
      Antitone A → (∀ n : ℕ,OrderedIncreasingEvent (I:=I) (A n)) → OrderedIncreasingEvent (⋂ n,A n)

private theorem orderedIncreasingCylinder_supSupport
    {A : Set (I→Bool)} {S : Finset I} {B : Set (S→Bool)}
    (hB : IsUpperSet B) (he : A=S.restrict ⁻¹' B) (U : Finset I) (hSU : S⊆U) :
    ∃ D : Set (U→Bool),IsUpperSet D ∧ A=U.restrict ⁻¹' D := by
  let t (z : U→Bool) (i : S) := z ⟨i.val,hSU i.property⟩
  refine ⟨t ⁻¹' B,fun x y hxy hx=>hB (fun i=>hxy ⟨i.val,hSU i.property⟩) hx,?_⟩
  rw [he]
  rfl

theorem orderedIncreasingCylinder_commonSupport
    {A B : Set (I→Bool)} (hA : OrderedIncreasingCylinder A) (hB : OrderedIncreasingCylinder B) :
    ∃ U : Finset I,∃ C D : Set (U→Bool),
      IsUpperSet C ∧ IsUpperSet D ∧ A=U.restrict ⁻¹' C ∧ B=U.restrict ⁻¹' D := by
  obtain ⟨S,C,hC,hCS⟩ := hA
  obtain ⟨T,D,hD,hDT⟩ := hB
  obtain ⟨c,hc,hAc⟩ := orderedIncreasingCylinder_supSupport hC hCS (S∪T) Finset.subset_union_left
  obtain ⟨d,hd,hBd⟩ := orderedIncreasingCylinder_supSupport hD hDT (S∪T) Finset.subset_union_right
  exact ⟨S∪T,c,d,hc,hd,hAc,hBd⟩

theorem orderedIncreasingCylinder_union {A B : Set (I→Bool)}
    (hA : OrderedIncreasingCylinder A) (hB : OrderedIncreasingCylinder B) :
    OrderedIncreasingCylinder (A∪B) := by
  obtain ⟨S,C,D,hC,hD,rfl,rfl⟩ := orderedIncreasingCylinder_commonSupport hA hB
  exact ⟨S,C∪D,fun _ _ h h' => h'.elim (fun hc=>Or.inl (hC h hc)) (fun hd=>Or.inr (hD h hd)),rfl⟩

theorem orderedIncreasingCylinder_inter {A B : Set (I→Bool)}
    (hA : OrderedIncreasingCylinder A) (hB : OrderedIncreasingCylinder B) :
    OrderedIncreasingCylinder (A∩B) := by
  obtain ⟨S,C,D,hC,hD,rfl,rfl⟩ := orderedIncreasingCylinder_commonSupport hA hB
  exact ⟨S,C∩D,fun _ _ h h' =>⟨hC h h'.1,hD h h'.2⟩,rfl⟩

theorem orderedIncreasingEvent_measurable {A : Set (I→Bool)} (hA : OrderedIncreasingEvent A) :
    MeasurableSet A := by
  induction hA with
  | atom h =>
    obtain ⟨S,B,_,rfl⟩ := h
    exact (Measurable.of_eval (fun i : S=>measurable_pi_apply i.val)) (Set.toFinite B).measurableSet
  | fromBelow _ _ ih => exact MeasurableSet.iUnion ih
  | fromAbove _ _ ih => exact MeasurableSet.iInter ih

theorem orderedIncreasingEvent_union {A B : Set (I→Bool)}
    (hA : OrderedIncreasingEvent A) (hB : OrderedIncreasingEvent B) :
    OrderedIncreasingEvent (A∪B) := by
  have hAtom : ∀ {A},OrderedIncreasingCylinder A → OrderedIncreasingEvent (A∪B) := by
    intro A ha
    induction hB with
    | atom hb => exact .atom (orderedIncreasingCylinder_union ha hb)
    | fromBelow h _ ih =>
      rw [Set.union_iUnion]
      exact .fromBelow (fun i j hij=>Set.union_subset_union_right _ (h hij)) ih
    | fromAbove h _ ih =>
      rw [Set.union_iInter]
      exact .fromAbove (fun i j hij=>Set.union_subset_union_right _ (h hij)) ih
  induction hA with
  | atom ha => exact hAtom ha
  | fromBelow h _ ih =>
    rw [Set.iUnion_union]
    exact .fromBelow (fun i j hij=>Set.union_subset_union_left _ (h hij)) ih
  | fromAbove h _ ih =>
    rw [Set.iInter_union]
    exact .fromAbove (fun i j hij=>Set.union_subset_union_left _ (h hij)) ih

theorem orderedIncreasingEvent_inter {A B : Set (I→Bool)}
    (hA : OrderedIncreasingEvent A) (hB : OrderedIncreasingEvent B) :
    OrderedIncreasingEvent (A∩B) := by
  have hAtom : ∀ {A},OrderedIncreasingCylinder A → OrderedIncreasingEvent (A∩B) := by
    intro A ha
    induction hB with
    | atom hb => exact .atom (orderedIncreasingCylinder_inter ha hb)
    | fromBelow h _ ih =>
      rw [Set.inter_iUnion]
      exact .fromBelow (fun i j hij=>Set.inter_subset_inter_right _ (h hij)) ih
    | fromAbove h _ ih =>
      rw [Set.inter_iInter]
      exact .fromAbove (fun i j hij=>Set.inter_subset_inter_right _ (h hij)) ih
  induction hA with
  | atom ha => exact hAtom ha
  | fromBelow h _ ih =>
    rw [Set.iUnion_inter]
    exact .fromBelow (fun i j hij=>Set.inter_subset_inter_left _ (h hij)) ih
  | fromAbove h _ ih =>
    rw [Set.iInter_inter]
    exact .fromAbove (fun i j hij=>Set.inter_subset_inter_left _ (h hij)) ih

private theorem orderedIncreasingEvent_empty : OrderedIncreasingEvent (∅ : Set (I→Bool)) :=
  .atom ⟨∅,∅,fun _ _ _ h=>False.elim h,rfl⟩

private theorem orderedIncreasingEvent_univ : OrderedIncreasingEvent (Set.univ : Set (I→Bool)) :=
  .atom ⟨∅,Set.univ,fun _ _ _ _=>Set.mem_univ _,rfl⟩

theorem orderedIncreasingEvent_iUnion (A : ℕ→Set (I→Bool))
    (hA : ∀ n,OrderedIncreasingEvent (A n)) :
    OrderedIncreasingEvent (⋃ n,A n) := by
  let C (n : ℕ) := ⋃ k : ℕ,⋃ _ : k<n,A k
  have h0 : C 0=∅ := by ext w; simp [C]
  have hs (n : ℕ) : C (n+1)=C n∪A n := by
    ext w
    simp only [C,Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨k,hk,hw⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
      · exact .inr hw
      · exact .inl ⟨k,hl,hw⟩
    · rintro (⟨k,hk,hw⟩|hw)
      · exact ⟨k,hk.trans (Nat.lt_succ_self _),hw⟩
      · exact ⟨n,Nat.lt_succ_self _,hw⟩
  have hc (n : ℕ) : OrderedIncreasingEvent (C n) := by
    induction n with
    | zero => rw [h0]; exact orderedIncreasingEvent_empty
    | succ n ih => rw [hs n]; exact orderedIncreasingEvent_union ih (hA n)
  have hmono : Monotone C := by
    intro n m hnm w hw
    simp only [C,Set.mem_iUnion] at hw ⊢
    obtain ⟨k,hk,hw⟩ := hw
    exact ⟨k,hk.trans_le hnm,hw⟩
  have he : ⋃ n,A n=⋃ n,C n := by
    ext w
    simp only [C,Set.mem_iUnion]
    exact ⟨fun ⟨k,hk⟩=>⟨k+1,k,Nat.lt_succ_self _,hk⟩,fun ⟨_,k,_,hk⟩=>⟨k,hk⟩⟩
  rw [he]
  exact .fromBelow hmono hc

theorem orderedIncreasingEvent_iInter (A : ℕ→Set (I→Bool))
    (hA : ∀ n,OrderedIncreasingEvent (A n)) :
    OrderedIncreasingEvent (⋂ n,A n) := by
  let C (n : ℕ) := ⋂ k : ℕ,⋂ _ : k<n,A k
  have h0 : C 0=Set.univ := by ext w; simp [C]
  have hs (n : ℕ) : C (n+1)=C n∩A n := by
    ext w
    simp only [C,Set.mem_iInter,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun k hk=>h k (hk.trans (Nat.lt_succ_self _)),h n (Nat.lt_succ_self _)⟩
    · rintro ⟨h,hn⟩ k hk
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
      · exact hn
      · exact h k hl
  have hc (n : ℕ) : OrderedIncreasingEvent (C n) := by
    induction n with
    | zero => rw [h0]; exact orderedIncreasingEvent_univ
    | succ n ih => rw [hs n]; exact orderedIncreasingEvent_inter ih (hA n)
  have hanti : Antitone C := by
    intro n m hnm w hw
    simp only [C,Set.mem_iInter] at hw ⊢
    exact fun k hk=>hw k (hk.trans_le hnm)
  have he : ⋂ n,A n=⋂ n,C n := by
    ext w
    simp only [C,Set.mem_iInter]
    exact ⟨fun h _ k _=>h k,fun h k=>h (k+1) k (Nat.lt_succ_self _)⟩
  rw [he]
  exact .fromAbove hanti hc

end TFIMCKG
