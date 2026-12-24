module
public import TFIMCKG.OrderedActualRationalLocalKernel

/-! Left-rational reconstruction is exact for the physical strict prefix,
including at jumps. At 0 take the explicit rational readout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators

abbrev OrderedUnitWorldlineTime := Set.Icc (0:ℝ) 1

def OrderedWorldlineLeftRegular (f : ℝ→Bool) : Prop :=
  ∀ t : OrderedUnitWorldlineTime, 0<t.val →
    ∃ a : ℝ, a<t.val ∧ ∀ u, a<u → u≤t.val → f u=f t.val

theorem orderedWorldlineLeftCut_finite {I : Type} [Fintype I] (τ : I→ℝ) (t : ℝ) :
    ∃ a<t, ∀ i, τ i<t → τ i<a := by
  have H (s : Finset I) : ∃ a<t,∀ i∈s, τ i<t → τ i<a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨t-1,by linarith,by simp⟩
    | insert i s hi ih =>
      obtain ⟨a,ha,hs⟩ := ih
      by_cases e : τ i<t
      · let b := max a ((τ i+t)/2)
        have hb : b<t := max_lt ha (by linarith)
        refine ⟨b,hb,?_⟩
        intro j hj h
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (show τ j<(τ j+t)/2 by linarith).trans_le (le_max_right _ _)
        · exact (hs j hj h).trans_le (le_max_left _ _)
      · refine ⟨a,ha,?_⟩
        intro j hj h
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact False.elim (e h)
        · exact hs j hj h
  obtain ⟨a,ha,hs⟩ := H (Finset.univ : Finset I)
  exact ⟨a,ha,fun i=>hs i (Finset.mem_univ _)⟩

theorem orderedPoissonWorldline_leftRegular {V : Type} [DecidableEq V]
    (w : OrderedPoissonWorldlineSample V) (x : V) :
    OrderedWorldlineLeftRegular (orderedPoissonWorldlinePath w x) := by
  intro t _
  obtain ⟨a,ha,hs⟩ := orderedWorldlineLeftCut_finite (fun i=>(w.2.2 i).2) t.val
  refine ⟨a,ha,?_⟩
  intro u hu htu
  have he : orderedWorldlinePrefixCount w.2 x u=orderedWorldlinePrefixCount w.2 x t.val := by
    unfold orderedWorldlinePrefixCount
    apply Finset.sum_congr rfl
    intro i _
    have hi : (w.2.2 i).2<u ↔ (w.2.2 i).2<t.val :=
      ⟨fun h=>h.trans_le htu,fun h=>(hs i h).trans hu⟩
    simp only [hi]
  simp only [orderedPoissonWorldlinePath,he]

def orderedWorldlineZeroRational : OrderedWorldlineRationalTime := ⟨0,by norm_num⟩

theorem orderedWorldline_exists_rational_between {a b : ℝ} (hb : b≤1)
    (ha : 0≤a) (h : a<b) :
    ∃ q : OrderedWorldlineRationalTime, a<(q.val:ℝ) ∧ (q.val:ℝ)<b := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn h
  have hq0 : 0≤q := by exact_mod_cast ha.trans hq₁.le
  let z : ℚ≥0 := ⟨q,hq0⟩
  have hz : (z:ℝ)=(q:ℝ) := (Rat.cast_nnratCast z).symm
  have hzt : (z:ℝ)<1 := by rw [hz]; exact hq₂.trans_le hb
  refine ⟨⟨z,by exact_mod_cast hzt⟩,?_⟩
  change a<(z:ℝ) ∧ (z:ℝ)<b
  rw [hz]
  exact ⟨hq₁,hq₂⟩

/-- True iff all rational readings sufficiently near from below are
true. The convention on inconsistent records is irrelevant. -/
def orderedWorldlineDecode {I : Type} (X : OrderedRationalRodArray I) (x : I)
    (t : OrderedUnitWorldlineTime) : Bool :=
  if t.val=0 then X (x,orderedWorldlineZeroRational)
  else if ∃ q : OrderedWorldlineRationalTime, (q.val:ℝ)<t.val ∧
      ∀ p : OrderedWorldlineRationalTime, (q.val:ℝ)<(p.val:ℝ) → (p.val:ℝ)<t.val → X (x,p)=true
    then true else false

theorem orderedWorldlineDecode_measurable {I : Type} (x : I) (t : OrderedUnitWorldlineTime) :
    Measurable (fun X : OrderedRationalRodArray I=>orderedWorldlineDecode X x t) := by
  let _ : Countable OrderedWorldlineRationalTime := Function.Injective.countable
    (f:=fun q : OrderedWorldlineRationalTime => (q.val:ℚ))
    (fun _ _ h=>Subtype.ext (Subtype.ext h))
  unfold orderedWorldlineDecode
  by_cases h : t.val=0
  · simp only [if_pos h]
    exact measurable_pi_apply _
  · simp only [if_neg h]
    apply Measurable.ite _ measurable_const measurable_const
    let C : OrderedWorldlineRationalTime→OrderedWorldlineRationalTime→Set (OrderedRationalRodArray I) :=
      fun q p=>if (q.val:ℝ)<(p.val:ℝ) ∧ (p.val:ℝ)<t.val then
        {X | X (x,p)=true} else Set.univ
    let D (q : OrderedWorldlineRationalTime) :=
      if (q.val:ℝ)<t.val then ⋂ p,C q p else ∅
    have hC (q p) : MeasurableSet (C q p) := by
      unfold C
      split_ifs
      · have hm : Measurable (fun X : OrderedRationalRodArray I=>X (x,p)) := measurable_pi_apply _
        exact hm (measurableSet_singleton true)
      · exact MeasurableSet.univ
    have hD (q) : MeasurableSet (D q) := by
      unfold D
      split_ifs
      · exact MeasurableSet.iInter (hC q)
      · exact MeasurableSet.empty
    have hSet : {X : OrderedRationalRodArray I | ∃ q : OrderedWorldlineRationalTime,
        (q.val:ℝ)<t.val ∧ ∀ p : OrderedWorldlineRationalTime,
        (q.val:ℝ)<(p.val:ℝ) → (p.val:ℝ)<t.val → X (x,p)=true} = ⋃ q,D q := by
      ext X
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      apply exists_congr
      intro q
      unfold D C
      by_cases hq : (q.val:ℝ)<t.val
      · simp only [hq, true_and, ite_true, Set.mem_iInter]
        apply forall_congr'
        intro p
        by_cases hp : (q.val:ℝ)<(p.val:ℝ) ∧ (p.val:ℝ)<t.val
        · rw [if_pos hp]
          exact ⟨fun H=>H hp.1 hp.2,fun H _ _=>H⟩
        · rw [if_neg hp]
          exact ⟨fun _=>Set.mem_univ _,fun _ h₁ h₂=>False.elim (hp ⟨h₁,h₂⟩)⟩
      · simp [hq]
    rw [hSet]
    exact MeasurableSet.iUnion hD

theorem orderedWorldlineDecode_read {I : Type} (P : I→ℝ→Bool) (x : I)
    (hP : OrderedWorldlineLeftRegular (P x)) (t : OrderedUnitWorldlineTime) :
    orderedWorldlineDecode (orderedWorldlineRationalRead P) x t = P x t.val := by
  by_cases hz : t.val=0
  · have hzero : (orderedWorldlineZeroRational.val:ℝ)=0 := by simp [orderedWorldlineZeroRational]
    simp [orderedWorldlineDecode,hz,orderedWorldlineRationalRead,hzero]
  · have ht : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm hz)
    obtain ⟨a,ha,hleft⟩ := hP t ht
    have hT : t.val≤1 := t.property.2
    have he : (∃ q : OrderedWorldlineRationalTime, (q.val:ℝ)<t.val ∧
      ∀ p : OrderedWorldlineRationalTime, (q.val:ℝ)<(p.val:ℝ) → (p.val:ℝ)<t.val →
        orderedWorldlineRationalRead P (x,p)=true) ↔ P x t.val=true := by
      constructor
      · rintro ⟨q,hq,hQ⟩
        obtain ⟨p,hp,hpt⟩ := orderedWorldline_exists_rational_between hT
          (le_max_left 0 _) (max_lt ht (max_lt ha hq))
        have hp₁ := (le_max_left a (q.val:ℝ)).trans_lt ((le_max_right 0 _).trans_lt hp)
        have hp₂ := (le_max_right a (q.val:ℝ)).trans_lt ((le_max_right 0 _).trans_lt hp)
        exact (hleft (p.val:ℝ) hp₁ hpt.le).symm.trans (hQ p hp₂ hpt)
      · intro h
        obtain ⟨q,hq,hqt⟩ := orderedWorldline_exists_rational_between hT
          (le_max_left 0 a) (max_lt ht ha)
        refine ⟨q,hqt,?_⟩
        intro p hqp hpt
        exact (hleft (p.val:ℝ) ((le_max_right 0 a).trans_lt (hq.trans hqp)) hpt.le).trans h
    unfold orderedWorldlineDecode
    rw [if_neg hz,he]
    cases hh : P x t.val <;> simp [hh]

end TFIMCKG
