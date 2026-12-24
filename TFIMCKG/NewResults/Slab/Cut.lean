module

public import TFIMCKG.NewResults.Slab.Match
public import TFIMCKG.CriticalSimonLiebFinite
import TFIMCKG.OrderedFKMarkedMeshUpper

/-!
# Cutting the color-restricted Ising model

The exterior is the set A in Simon–Lieb. A contact runs from the
inner endpoint in A to the outer endpoint in its complement. The two
directions of comparison use the same nonnegative incidence weight.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (s d : E → V) (A : Set V) {J : E → ℝ}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem simonInsideWeight_nonneg (hJ : ∀ e, 0 ≤ J e) (e : E) :
    0 ≤ simonInsideWeight s d A J e := by
  rw [simonInsideWeight]
  split
  · exact hJ e
  · exact le_rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem simonInsideWeight_le (hJ : ∀ e, 0 ≤ J e) (e : E) :
    simonInsideWeight s d A J e ≤ J e := by
  rw [simonInsideWeight]
  split
  · exact le_rfl
  · exact hJ e

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaCoupling_inside (J : E → ℝ) (c : SpinConfig V) :
    replicaCoupling s d (simonInsideWeight s d A J) c =
      simonInsideWeight s d A (replicaCoupling s d J c) := by
  funext e
  simp only [replicaCoupling, simonInsideWeight]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaCoupling_reorient (J : E → ℝ) (c : SpinConfig V) (e : E) :
    replicaCoupling s d J c e =
      if c (simonInner s d A e) = c (simonOuter s d A e) then 2 * J e else 0 := by
  by_cases h : s e ∈ A
  · simp [replicaCoupling,simonInner,simonOuter,h]
  · simp [replicaCoupling,simonInner,simonOuter,h,eq_comm]

/-- The total cost of adding back all crossings, uniform in color. -/
def replicaCrossCost (J : E → ℝ) : ℝ :=
  ∑ e, if simonCrossing s d A e then 2 * J e else 0

omit [Fintype V] [DecidableEq V] in
theorem replicaCrossCost_nonneg (hJ : ∀ e, 0 ≤ J e) : 0 ≤ replicaCrossCost s d A J := by
  refine Finset.sum_nonneg fun e _ => ?_
  split
  · exact mul_nonneg (by norm_num) (hJ e)
  · exact le_rfl

/-- The exterior correlation times the possible bridge weight. -/
def replicaIncidence (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a : V)
    (e : SimonCrossingEdge s d A) : ℝ :=
  2 * J e.val * replicaPair s d (simonInsideWeight s d A J) c h a (simonInner s d A e.val)

theorem replicaIncidence_nonneg (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (a : V) (e : SimonCrossingEdge s d A) : 0 ≤ replicaIncidence s d A J c h a e :=
  mul_nonneg (mul_nonneg (by norm_num) (hJ _))
    (replicaPair_mem_unit s d (simonInsideWeight_nonneg s d A hJ) c h a _).1

/-- Discard the final correlation after the first crossing but keep the
color requirement at the incidence on the other side. -/
theorem replicaPair_le_incidences (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    replicaPair s d J c h a b ≤
      2 * ∑ e : SimonCrossingEdge s d A,
        if c (simonOuter s d A e.val) = h then replicaIncidence s d A J c h a e else 0 := by
  by_cases h₁ : c a = h
  swap
  · rw [replicaPair_zero s d J c h a b h₁]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => ?_)
    split
    · exact replicaIncidence_nonneg s d A hJ c h a e
    · exact le_rfl
  subst h
  have hn := replicaCoupling_nonneg s d hJ c
  rw [replicaPair_left, disorderedZeroTwoPoint_eq_FK, Finset.mul_sum]
  refine (simonLieb_finite s d A ha hb _ hn).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← disorderedZeroTwoPoint_eq_FK, ← disorderedZeroTwoPoint_eq_FK, ← replicaCoupling_inside,
    ← replicaPair_left s d _ c a]
  have ho := (disorderedIsingZeroTwoPoint_mem_unit s d hn (simonOuter s d A e.val) b).2
  have hi := (replicaPair_mem_unit s d (simonInsideWeight_nonneg s d A hJ) c (c a)
    a (simonInner s d A e.val)).1
  have ht : 0 ≤ Real.tanh (replicaCoupling s d J c e.val) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hn _)) (Real.cosh_pos _).le
  refine (mul_le_of_le_one_right (mul_nonneg ht hi) ho).trans ?_
  refine (mul_le_mul_of_nonneg_right (orderedFK_tanh_le_twice (hn e.val)) hi).trans ?_
  rw [replicaCoupling_reorient s d A]
  by_cases he : c (simonInner s d A e.val) = c a
  · by_cases he' : c (simonOuter s d A e.val) = c a
    · rw [ite_eq_left (he.trans he'.symm), ite_eq_left he', replicaIncidence, mul_assoc]
    · rw [ite_eq_right (fun heq => he' (heq.symm.trans he)), ite_eq_right he', mul_zero, zero_mul]
  · have hz := replicaPair_zero s d (simonInsideWeight s d A J) c (c a)
      (simonInner s d A e.val) a he
    rw [replicaPair_comm s d _ c _ _ a] at hz
    simp only [hz,replicaIncidence,mul_zero,ite_self,le_refl]

/-- Removing all crossing edges leaves both internal graphs available
as subgraphs of the same Ising model. -/
def replicaSeparated (J : E → ℝ) (c : SpinConfig V) (e : E) : ℝ :=
  if simonCrossing s d A e then 0 else replicaCoupling s d J c e

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaSeparated_bounds (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (e : E) :
    0 ≤ replicaSeparated s d A J c e ∧
    replicaSeparated s d A J c e ≤ replicaCoupling s d J c e ∧
    replicaCoupling s d J c e - replicaSeparated s d A J c e ≤
      if simonCrossing s d A e then 2 * J e else 0 := by
  have hn := replicaCoupling_nonneg s d hJ c e
  unfold replicaSeparated
  split
  · refine ⟨le_rfl, hn, ?_⟩
    rw [sub_zero, replicaCoupling]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hJ _)
  · exact ⟨hn, le_rfl, (sub_self _).le⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaSeparated_inside (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V)
    {B : Set V} (hB : B = A ∨ B = Aᶜ) (e : E) :
    replicaCoupling s d (simonInsideWeight s d B J) c e ≤ replicaSeparated s d A J c e := by
  rw [replicaCoupling_inside, simonInsideWeight]
  split
  next he =>
    have h0 : ¬simonCrossing s d A e := by
      rcases hB with rfl | rfl
      · simp [simonCrossing,simonInner,simonOuter,he.1,he.2]
      · simp only [Set.mem_compl_iff] at he
        simp [simonCrossing,simonInner,simonOuter,he.1,he.2]
    rw [replicaSeparated,ite_eq_right h0]
  · exact (replicaSeparated_bounds s d A hJ c e).1

private theorem replicaIncidence_mul_le (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V)
    (h : Bool) (a b : V) (e : SimonCrossingEdge s d A) :
    replicaIncidence s d A J c h a e *
      replicaPair s d (simonInsideWeight s d Aᶜ J) c h (simonOuter s d A e.val) b ≤
    (replicaCoupling s d J c e.val - replicaSeparated s d A J c e.val) *
      (disorderedIsingZeroTwoPoint s d (replicaSeparated s d A J c) a (simonInner s d A e.val) *
       disorderedIsingZeroTwoPoint s d (replicaSeparated s d A J c) (simonOuter s d A e.val) b) := by
  have hn := fun i => (replicaSeparated_bounds s d A hJ c i).1
  have hp (i j) := (disorderedIsingZeroTwoPoint_mem_unit s d hn i j).1
  have hc := sub_nonneg.mpr (replicaSeparated_bounds s d A hJ c e.val).2.1
  have h₀ := mul_nonneg hc (mul_nonneg (hp a (simonInner s d A e.val))
    (hp (simonOuter s d A e.val) b))
  rw [replicaIncidence,mul_assoc,replicaPair,replicaPair]
  split
  next hi =>
    split
    next ho =>
      have he : replicaCoupling s d J c e.val - replicaSeparated s d A J c e.val = 2 * J e.val := by
        rw [replicaSeparated,ite_eq_left e.property,sub_zero,replicaCoupling_reorient s d A,
          ite_eq_left (hi.2.trans ho.1.symm)]
      rw [he]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (hJ _))
      exact mul_le_mul
        (disorderedIsingZeroTwoPoint_mono s d
          (replicaCoupling_nonneg s d (simonInsideWeight_nonneg s d A hJ) c)
          (replicaSeparated_inside s d A hJ c (.inl rfl)) _ _)
        (disorderedIsingZeroTwoPoint_mono s d
          (replicaCoupling_nonneg s d (simonInsideWeight_nonneg s d Aᶜ hJ) c)
          (replicaSeparated_inside s d A hJ c (.inr rfl)) _ _)
        (disorderedIsingZeroTwoPoint_mem_unit s d
          (replicaCoupling_nonneg s d (simonInsideWeight_nonneg s d Aᶜ hJ) c) _ _).1
        (hp _ _)
    · rw [mul_zero,mul_zero]
      exact h₀
  · rw [zero_mul,mul_zero]
    exact h₀

/-- Conversely, the full correlation pays for the sum of the
incidences followed by an internal connection in the prescribed color. -/
theorem replicaIncidences_le_pair (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (a b : V) :
    ∑ e : SimonCrossingEdge s d A, replicaIncidence s d A J c h a e *
      replicaPair s d (simonInsideWeight s d Aᶜ J) c h (simonOuter s d A e.val) b ≤
    (1 + replicaCrossCost s d A J) * replicaPair s d J c h a b := by
  by_cases ha : c a = h
  swap
  · simp only [replicaIncidence,replicaPair_zero s d _ c h a _ ha,mul_zero,
      zero_mul,Finset.sum_const_zero,le_refl]
  by_cases hb : c b = h
  swap
  · have hz (K : E → ℝ) (x) : replicaPair s d K c h x b = 0 :=
      ite_eq_right fun he => hb he.2
    simp only [hz,mul_zero,Finset.sum_const_zero,le_refl]
  have hn := fun i => (replicaSeparated_bounds s d A hJ c i).1
  have hl := fun i => (replicaSeparated_bounds s d A hJ c i).2.1
  let f : SimonCrossingEdge s d A ↪ E := Function.Embedding.subtype _
  have hf (e : SimonCrossingEdge s d A) :
      (simonInner s d A e.val = s (f e) ∧ simonOuter s d A e.val = d (f e)) ∨
      (simonInner s d A e.val = d (f e) ∧ simonOuter s d A e.val = s (f e)) := by
    by_cases he : s e.val ∈ A <;> simp [simonInner,simonOuter,he,f]
  have hc := disorderedIsingZeroTwoPoint_contacts s d hn hl a b f _ _ hf
  refine (Finset.sum_le_sum fun e _ => replicaIncidence_mul_le s d A hJ c h a b e).trans ?_
  refine (le_add_of_nonneg_left
    (disorderedIsingZeroTwoPoint_mem_unit s d hn a b).1).trans (hc.trans ?_)
  rw [replicaPair,ite_eq_left (And.intro ha hb)]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (Finset.sum_le_sum fun e _ => (replicaSeparated_bounds s d A hJ c e).2.2))
    (disorderedIsingZeroTwoPoint_mem_unit s d (replicaCoupling_nonneg s d hJ c) a b).1

end TFIMCKG
