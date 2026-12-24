module
public import TFIMCKG.OrderedPeriodicPoissonReadout
public import Mathlib.Probability.ConditionalProbability

/-! The common continuum reference for longitudinal spin worldsheets.
One independent fair initial sign per site is adjoined to the actual
common marked Poisson process. The raw process is then conditioned on
even total count at EACH site, not just even overall count. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Finite uniform sign tape is the product fair-sign law. -/
def orderedFairWorldlineSigns (V : Type*) [Fintype V] : Measure (V→Bool) :=
  ((1/2:ℝ≥0∞)^(Fintype.card V)) • Measure.count

theorem orderedFairWorldlineSigns_singleton (a : V→Bool) :
    (orderedFairWorldlineSigns V).real {a} = ((1:ℝ)/2)^(Fintype.card V) := by
  simp [orderedFairWorldlineSigns,measureReal_def,Measure.smul_apply,ENNReal.toReal_div]

instance orderedFairWorldlineSigns_prob (V : Type*) [Fintype V] :
    IsProbabilityMeasure (orderedFairWorldlineSigns V) := by
  constructor
  rw [orderedFairWorldlineSigns, Measure.smul_apply, smul_eq_mul]
  simp only [← Finset.coe_univ,Measure.count_apply_finset,Finset.card_univ,Fintype.card_fun,Fintype.card_bool]
  rw [Nat.cast_pow]
  rw [← mul_pow]
  change ((1/2:ℝ≥0∞)*2)^(Fintype.card V)=1
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),one_pow]

abbrev OrderedPoissonWorldlineSample (V : Type*) := (V→Bool) × PoissonIIDMarks (V×ℝ)

def orderedPoissonWorldlineRaw (r : ℝ≥0) (p : V→ℝ≥0) : Measure (OrderedPoissonWorldlineSample V) :=
  (orderedFairWorldlineSigns V).prod (markedPoissonCircleLaw r p)

/-- Number of marks on the designated rod strictly before `t`. On the
common support all physical times are in the half-open unit interval. -/
def orderedWorldlinePrefixCount (z : PoissonIIDMarks (V×ℝ)) (x : V) (t : ℝ) : ℕ :=
  ∑ i : Fin z.1, if (z.2 i).1=x ∧ (z.2 i).2<t then 1 else 0

theorem orderedWorldlinePrefixCount_measurable (x : V) (t : ℝ) :
    Measurable (fun z : PoissonIIDMarks (V×ℝ)=>orderedWorldlinePrefixCount z x t) := by
  apply (measurable_markList_iff _).mpr
  intro n
  change Measurable (fun z : Fin n→V×ℝ => ∑ i, if (z i).1=x ∧ (z i).2<t then (1:ℕ) else 0)
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite
  · have hm : Measurable (fun z : Fin n→V×ℝ => (z i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    exact ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x)).inter
      (measurableSet_lt hm (measurable_const (a:=t)))
  · exact measurable_const
  · exact measurable_const

def orderedPoissonWorldlinePath (w : OrderedPoissonWorldlineSample V) (x : V) (t : ℝ) : Bool :=
  if orderedWorldlinePrefixCount w.2 x t % 2 = 0 then w.1 x else !(w.1 x)

theorem orderedPoissonWorldlinePath_measurable (x : V) (t : ℝ) :
    Measurable (fun w : OrderedPoissonWorldlineSample V => orderedPoissonWorldlinePath w x t) := by
  unfold orderedPoissonWorldlinePath
  apply Measurable.ite
  · exact (((measurable_of_countable (fun n : ℕ=>n%2)).comp
      ((orderedWorldlinePrefixCount_measurable x t).comp measurable_snd)) (measurableSet_singleton 0))
  · exact (measurable_pi_apply x).comp measurable_fst
  · exact (measurable_of_countable Bool.not).comp ((measurable_pi_apply x).comp measurable_fst)

theorem orderedPoissonWorldlineRead_measurable (M : ℕ) :
    Measurable (orderedWorldlineRead (orderedPoissonWorldlinePath (V := V)) M) := by
  apply Measurable.of_eval
  intro z
  exact orderedPoissonWorldlinePath_measurable z.1 (orderedWorldlineStepTime M z.2)

/-- Every rod closes independently in parity, not in law after conditioning. -/
def orderedPoissonWorldlineCloses : Set (OrderedPoissonWorldlineSample V) :=
  {w | ∀ x, orderedWorldlinePrefixCount w.2 x 1 % 2 = 0}

theorem orderedPoissonWorldlineCloses_measurable :
    MeasurableSet (orderedPoissonWorldlineCloses (V := V)) := by
  have h : orderedPoissonWorldlineCloses (V := V) =
      ⋂ x : V,{w | orderedWorldlinePrefixCount w.2 x 1 % 2 = 0} := by ext w; simp [orderedPoissonWorldlineCloses]
  rw [h]
  apply MeasurableSet.iInter
  intro x
  exact ((measurable_of_countable (fun n : ℕ=>n%2)).comp
      ((orderedWorldlinePrefixCount_measurable x 1).comp measurable_snd)) (measurableSet_singleton 0)

def orderedPoissonWorldlineBridge (r : ℝ≥0) (p : V→ℝ≥0) :
    Measure (OrderedPoissonWorldlineSample V) :=
  ProbabilityTheory.cond (orderedPoissonWorldlineRaw r p) (orderedPoissonWorldlineCloses (V := V))

end TFIMCKG
