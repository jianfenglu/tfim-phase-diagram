module
public import TFIMCKG.OrderedInfiniteFKColorMixture
public import TFIMCKG.OrderedWorldlineLeftRational
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! A countable choice of literal FK cluster addresses. Only the needed
geometric interface is assumed: inside-pair events, equivalence of
reachability, and positive-length time pieces in each point's own
spatial rod. No infinite FK law, regularity of the actual mark process,
uniqueness, or Edwards–Sokal registration is constructed here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical

abbrev OrderedRationalFKPoint := (ℤ×ℤ) × OrderedWorldlineRationalTime

def orderedRationalFKPoint_real (p : OrderedRationalFKPoint) : OrderedContinuumFKPoint :=
  (p.1,⟨(p.2.val:ℝ),by
    constructor
    · exact_mod_cast (show 0≤p.2.val by exact zero_le)
    · exact_mod_cast p.2.property⟩)

theorem orderedRationalFKPoint_countable : Countable OrderedRationalFKPoint := by
  let _ : Countable OrderedWorldlineRationalTime := Function.Injective.countable
    (f:=fun q : OrderedWorldlineRationalTime=>(q.val:ℚ))
    (fun _ _ h=>Subtype.ext (Subtype.ext h))
  infer_instance

@[instance_reducible] def orderedRationalFKPoint_encodable : Encodable OrderedRationalFKPoint :=
  @Encodable.ofCountable OrderedRationalFKPoint orderedRationalFKPoint_countable

def orderedRationalFKEnumeration (n : ℕ) : OrderedRationalFKPoint :=
  letI := orderedRationalFKPoint_encodable
  (Encodable.decode n).getD ((0,0),orderedWorldlineZeroRational)

theorem orderedRationalFKEnumeration_surjective : Function.Surjective orderedRationalFKEnumeration := by
  exact @Encodable.surjective_decode_getD _ orderedRationalFKPoint_encodable
    ((0,0),orderedWorldlineZeroRational)

variable {G : Type*}
variable (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G)

/-- This is indexed independently of the configuration and thus can
be used to read the i.i.d. color tape. Zero is reserved for points with
no rational witness. -/
def orderedRationalFKAddress (w : G) (p : OrderedContinuumFKPoint) : ℕ :=
  if h : ∃ n, w∈orderedContinuumFKReached inside p
    (orderedRationalFKPoint_real (orderedRationalFKEnumeration n))
  then Nat.find h + 1
  else 0

abbrev OrderedFKReachedEquivalence (w : G) : Prop :=
  Equivalence (fun p q => w ∈ orderedContinuumFKReached inside p q)

abbrev OrderedFKSameSiteRational (w : G) : Prop :=
  ∀ p : OrderedContinuumFKPoint, ∃ t : OrderedWorldlineRationalTime,
    w∈orderedContinuumFKReached inside p (orderedRationalFKPoint_real (p.1,t))

/-- The interval may lie on either side of the input time, as for a
half-open rod piece. In particular we do not require the input time
itself to be an interior point of that interval. -/
theorem orderedFKSameSiteRational_of_time_interval {w : G}
    (h : ∀ p : OrderedContinuumFKPoint, ∃ a b : ℝ, 0≤a ∧ a<b ∧ b≤1 ∧
      ∀ t : Set.Ico (0:ℝ) 1, a<t.val → t.val<b →
        w∈orderedContinuumFKReached inside p (p.1,t)) :
    OrderedFKSameSiteRational inside w := by
  intro p
  obtain ⟨a,b,ha,hab,hb,hconn⟩ := h p
  obtain ⟨q,hqa,hqb⟩ := orderedWorldline_exists_rational_between hb ha hab
  exact ⟨q,hconn (orderedRationalFKPoint_real (p.1,q)).2 hqa hqb⟩

private theorem orderedFKLeastAddress_succ_iff (P : ℕ→Prop) (n : ℕ) :
    (if h : ∃ j,P j then Nat.find h+1 else 0) = n+1 ↔ P n ∧ ∀ j<n, ¬P j := by
  by_cases h : ∃ j,P j
  · rw [dite_eq_left h, Nat.add_right_cancel_iff]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h,fun _ hj=>Nat.find_min h hj⟩
    · rintro ⟨hn,hmin⟩
      exact le_antisymm (Nat.find_min' h hn) (Nat.le_of_not_gt (fun hh=>hmin _ hh (Nat.find_spec h)))
  · have hn : ¬P n := fun hn=>h ⟨n,hn⟩
    simp [h,hn]

theorem orderedRationalFKAddress_class_iff {w : G}
    (heq : OrderedFKReachedEquivalence inside w)
    (hrat : OrderedFKSameSiteRational inside w) (p q : OrderedContinuumFKPoint) :
    orderedRationalFKAddress inside w p = orderedRationalFKAddress inside w q ↔
      w∈orderedContinuumFKReached inside p q := by
  let P (x : OrderedContinuumFKPoint) (n : ℕ) :=
    w∈orderedContinuumFKReached inside x
      (orderedRationalFKPoint_real (orderedRationalFKEnumeration n))
  have hP (x : OrderedContinuumFKPoint) : ∃ n,P x n := by
    obtain ⟨t,ht⟩ := hrat x
    obtain ⟨i,hi⟩ := orderedRationalFKEnumeration_surjective (x.1,t)
    exact ⟨i,by simpa only [P,hi] using ht⟩
  change (if h : ∃ n,P p n then Nat.find h+1 else 0) =
    (if h : ∃ n,P q n then Nat.find h+1 else 0) ↔ _
  rw [dite_eq_left (hP p),dite_eq_left (hP q),Nat.add_right_cancel_iff]
  constructor
  · intro h
    have hp := Nat.find_spec (hP p)
    have hq := Nat.find_spec (hP q)
    rw [←h] at hq
    exact heq.trans hp (heq.symm hq)
  · intro hpq
    have hsame (n : ℕ) : P p n ↔ P q n :=
      ⟨fun hp=>heq.trans (heq.symm hpq) hp,fun hq=>heq.trans hpq hq⟩
    exact le_antisymm (Nat.find_min' (hP p) ((hsame _).mpr (Nat.find_spec (hP q))))
      (Nat.find_min' (hP q) ((hsame _).mp (Nat.find_spec (hP p))))

def orderedRationalFKUnbounded (p : OrderedContinuumFKPoint) : Set G :=
  ⋂ n : ℕ, ⋃ j : ℕ,
    if n < max (orderedRationalFKEnumeration j).1.1.natAbs
      (orderedRationalFKEnumeration j).1.2.natAbs
    then orderedContinuumFKReached inside p
      (orderedRationalFKPoint_real (orderedRationalFKEnumeration j))
    else ∅

theorem orderedRationalFKUnbounded_mem_iff {w : G}
    (heq : OrderedFKReachedEquivalence inside w)
    (hrat : OrderedFKSameSiteRational inside w) (p : OrderedContinuumFKPoint) :
    w∈orderedRationalFKUnbounded inside p ↔ w∈orderedContinuumFKUnbounded inside p := by
  constructor
  · intro hw
    change ∀ n : ℕ,∃ q : OrderedContinuumFKPoint, n < max q.1.1.natAbs q.1.2.natAbs ∧
      w∈orderedContinuumFKReached inside p q
    intro n
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hw n)
    split at hj
    next h => exact ⟨orderedRationalFKPoint_real (orderedRationalFKEnumeration j),h,hj⟩
    next => exact False.elim (Set.notMem_empty w hj)
  · intro hw
    refine Set.mem_iInter.mpr (fun n=>Set.mem_iUnion.mpr ?_)
    obtain ⟨q,hq,hpq⟩ := hw n
    obtain ⟨t,ht⟩ := hrat q
    obtain ⟨j,hj⟩ := orderedRationalFKEnumeration_surjective (q.1,t)
    refine ⟨j,?_⟩
    rw [hj,ite_eq_left hq]
    exact heq.trans hpq ht

variable [MeasurableSpace G]
variable (hm : ∀ R p j, MeasurableSet (inside R p
  (orderedRationalFKPoint_real (orderedRationalFKEnumeration j))))

include hm in
theorem orderedRationalFKAddress_measurable (p : OrderedContinuumFKPoint) :
    Measurable (fun w=>orderedRationalFKAddress inside w p) := by
  let C (j : ℕ) := orderedContinuumFKReached inside p
    (orderedRationalFKPoint_real (orderedRationalFKEnumeration j))
  have hC (j : ℕ) : MeasurableSet (C j) := MeasurableSet.iUnion (fun R=>hm R p j)
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have hZ : (fun w=>orderedRationalFKAddress inside w p) ⁻¹' {0} = (⋃ j : ℕ,C j)ᶜ := by
      ext w
      change (if h : ∃ j,w∈C j then Nat.find h+1 else 0) ∈ ({0}:Set ℕ) ↔ _
      simp only [Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_iUnion]
      by_cases he : ∃ j,w∈C j <;> simp [he]
    rw [hZ]
    exact (MeasurableSet.iUnion hC).compl
  | succ n =>
    have hN : (fun w=>orderedRationalFKAddress inside w p) ⁻¹' {n+1} =
        C n ∩ ⋂ j : ℕ, if j<n then (C j)ᶜ else Set.univ := by
      ext w
      change (if h : ∃ j,w∈C j then Nat.find h+1 else 0) = n+1 ↔ _
      rw [orderedFKLeastAddress_succ_iff]
      simp only [Set.mem_inter_iff,Set.mem_iInter]
      refine and_congr_right' ?_
      constructor
      · intro h j
        by_cases hj : j<n
        · simpa only [ite_eq_left hj,Set.mem_compl_iff] using h j hj
        · simp [hj]
      · intro h j hj
        simpa only [ite_eq_left hj,Set.mem_compl_iff] using h j
    rw [hN]
    exact (hC n).inter (MeasurableSet.iInter (fun j=>by
      by_cases hj : j<n
      · simpa only [ite_eq_left hj] using (hC j).compl
      · simp [hj]))

include hm in
theorem orderedRationalFKUnbounded_measurable (p : OrderedContinuumFKPoint) :
    MeasurableSet (orderedRationalFKUnbounded inside p) := by
  unfold orderedRationalFKUnbounded
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro j
  split
  · exact MeasurableSet.iUnion (fun R=>hm R p j)
  · exact MeasurableSet.empty

include hm in
theorem orderedContinuumFKUnbounded_nullMeasurable (μ : Measure G)
    (hgood : ∀ᵐ w ∂μ, OrderedFKReachedEquivalence inside w ∧ OrderedFKSameSiteRational inside w)
    (p : OrderedContinuumFKPoint) :
    NullMeasurableSet (orderedContinuumFKUnbounded inside p) μ := by
  apply (orderedRationalFKUnbounded_measurable inside hm p).nullMeasurableSet.congr
  filter_upwards [hgood] with w hw
  exact propext (orderedRationalFKUnbounded_mem_iff inside hw.1 hw.2 p)

def orderedInfiniteFKColorAddresses_of_rational_complete (μ : Measure G) [μ.IsComplete]
    (hgood : ∀ᵐ w ∂μ, OrderedFKReachedEquivalence inside w ∧ OrderedFKSameSiteRational inside w)
    (hUnique : ∀ᵐ w ∂μ, ∀ p q,
      w∈orderedContinuumFKUnbounded inside p → w∈orderedContinuumFKUnbounded inside q →
        w∈orderedContinuumFKReached inside p q) :
    OrderedInfiniteFKColorAddresses μ inside where
  address := orderedRationalFKAddress inside
  address_measurable := orderedRationalFKAddress_measurable inside hm
  unbounded_measurable := fun p=>(orderedContinuumFKUnbounded_nullMeasurable inside hm μ hgood p).measurable_of_complete
  finite_class_address := by
    filter_upwards [hgood] with w hw p q _ _
    exact orderedRationalFKAddress_class_iff inside hw.1 hw.2 p q
  at_most_one_unbounded := hUnique

/-- If the carrier itself consists only of geometrically regular
configurations, exact measurability on the original sigma algebra needs
no completion at all. -/
def orderedInfiniteFKColorAddresses_of_rational (μ : Measure G)
    (hgood : ∀ w : G, OrderedFKReachedEquivalence inside w ∧ OrderedFKSameSiteRational inside w)
    (hUnique : ∀ᵐ w ∂μ, ∀ p q,
      w∈orderedContinuumFKUnbounded inside p → w∈orderedContinuumFKUnbounded inside q →
        w∈orderedContinuumFKReached inside p q) :
    OrderedInfiniteFKColorAddresses μ inside where
  address := orderedRationalFKAddress inside
  address_measurable := orderedRationalFKAddress_measurable inside hm
  unbounded_measurable := fun p=>by
    have he : orderedRationalFKUnbounded inside p = orderedContinuumFKUnbounded inside p := by
      ext w
      exact orderedRationalFKUnbounded_mem_iff inside (hgood w).1 (hgood w).2 p
    rw [←he]
    exact orderedRationalFKUnbounded_measurable inside hm p
  finite_class_address := ae_of_all _ (fun w p q _ _=>
    orderedRationalFKAddress_class_iff inside (hgood w).1 (hgood w).2 p q)
  at_most_one_unbounded := hUnique

end TFIMCKG
