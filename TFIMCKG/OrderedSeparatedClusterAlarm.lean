module
public import TFIMCKG.OrderedDisjointInternalColors
public import TFIMCKG.OrderedSeparatedGeometryColor

/-! On a fixed FK geometry, use exactly the two time-zero small-cluster
alarms to dominate a closed edge. Distinct good comparison boxes have
disjoint alarm supports if every relevant small cluster is internal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {C X E V : Type*} [Fintype C]

def orderedSmallClusterAlarm (blocks : Bool→Finset X) (q : X→C)
    (small : C→Prop) (a : ℝ) (color : C→Bool) : Prop :=
  ∃ t, a≤|orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) color|

def orderedSmallAlarmSupport (blocks : Bool→Finset X) (q : X→C)
    (small : C→Prop) : Set C :=
  {c | ∃ t,orderedSmallFiberWeight (blocks t) q small c ≠0}

theorem orderedSmallAlarm_local (blocks : Bool→Finset X) (q : X→C) (small : C→Prop) (a : ℝ) :
    OrderedColorLocal (orderedSmallClusterAlarm blocks q small a) (orderedSmallAlarmSupport blocks q small) := by
  intro f g he
  have hh (t : Bool) :
      orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) f =
      orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) g := by
    unfold orderedClusterColorSum
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : orderedSmallFiberWeight (blocks t) q small c=0
    · simp [hz]
    · rw [he c ⟨t,hz⟩]
  unfold orderedSmallClusterAlarm
  simp_rw [hh]

theorem orderedSmallAlarm_mass (blocks : Bool→Finset X) (q : X→C) (small : C→Prop)
    (a D : ℝ) (ha : 0≤a) (hD : 0<D)
    (hBudget : ∀ t,(∑ c,(orderedSmallFiberWeight (blocks t) q small c)^2)≤D) :
    orderedClusterColorMass (orderedSmallClusterAlarm blocks q small a)≤
      4*Real.exp (-a^2/(2*D)) := by
  let P (t : Bool) (color : C→Bool) :=
    a≤|orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) color|
  have hP (t : Bool) := orderedClusterColor_abs_le (orderedSmallFiberWeight (blocks t) q small)
    a D ha hD (hBudget t)
  have hSub : ∀ col,orderedSmallClusterAlarm blocks q small a col→P false col∨P true col := by
    rintro color ⟨t,ht⟩
    cases t
    · exact Or.inl ht
    · exact Or.inr ht
  exact (orderedClusterColorMass_mono hSub).trans
    ((orderedClusterColorMass_union_le _ _).trans (by linarith only [hP false,hP true]))

theorem orderedSmallAlarm_contains_closed (blocks : Bool→Finset X) (q : X→C) (W : C)
    (small : C→Prop) (hW : ¬small W) (a B : ℝ)
    (hBig : ∀ t,B+a≤orderedBlockClusterOccupancy (blocks t) q W)
    (hComp : ∀ t,(∑ c,orderedCompetitorFiberWeight (blocks t) q W small c)≤B)
    (color : C→Bool)
    (hClosed : ¬∃ k : Bool,∀ t,orderedBlockSpinLabels blocks (fun x=>color (q x)) t=some k) :
    orderedSmallClusterAlarm blocks q small a color := by
  by_contra hn
  apply hClosed
  refine ⟨color W,fun t=>?_⟩
  exact orderedBlockColor_agrees_of_good_geometry blocks q W small hW t color a B (hBig t) (hComp t)
    (lt_of_not_ge (fun h=>hn ⟨t,h⟩))

theorem orderedAlarm_supports_disjoint_of_internal
    (Vset : C→Set V) (hV : ∀ c,(Vset c).Nonempty)
    (R T : Set V) (hRT : Disjoint R T) (S Q : Set C)
    (hSR : ∀ c∈S,Vset c⊆R) (hQT : ∀ c∈Q,Vset c⊆T) : Disjoint S Q := by
  apply Set.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨v,hv⟩ := hV c
  exact Set.disjoint_left.mp hRT (hSR c hc hv) (hQT c hc' hv)

/-- A geometry bad flag contributes no color restriction; the support
sets of actual good alarms are the only ones whose separation matters. -/
theorem orderedSeparated_alarm_paid {E : Type*} (I : Finset E) (Bad : E→Prop)
    (Closed Alarm : E→(C→Bool)→Prop) (S : E→Set C) (η : ℝ) (hη : 0≤η)
    (hLocal : ∀ e∈I,¬Bad e→OrderedColorLocal (Alarm e) (S e))
    (hDisj : ∀ e∈I,∀ f∈I,e≠f→¬Bad e→¬Bad f→Disjoint (S e) (S f))
    (hClose : ∀ e∈I,¬Bad e→∀ col,Closed e col→Alarm e col)
    (hAlarm : ∀ e∈I,¬Bad e→ orderedClusterColorMass (Alarm e)≤η) :
    orderedClusterColorMass (fun col=>∀ e∈I,Closed e col)≤
      ∏ e∈I,(η+if Bad e then 1 else 0) := by
  let P (e : E) (f : C→Bool) := if Bad e then True else Alarm e f
  let Q (e : E) := if Bad e then (∅ : Set C) else S e
  have hP : ∀ e∈I,OrderedColorLocal (P e) (Q e) := by
    intro e he
    by_cases hb : Bad e
    · simp [P,Q,hb,OrderedColorLocal]
    · simpa [P,Q,hb] using hLocal e he hb
  have hQ : ∀ e∈I,∀ f∈I,e≠f→ Disjoint (Q e) (Q f) := by
    intro e he f hf h
    by_cases hb : Bad e <;> by_cases hd : Bad f
    · simp [Q,hb,hd]
    · simp [Q,hb,hd]
    · simp [Q,hb,hd]
    · simpa [Q,hb,hd] using hDisj e he f hf h hb hd
  calc
    _ ≤ orderedClusterColorMass (fun col=>∀ e∈I,P e col) := by
      apply orderedClusterColorMass_mono
      intro col h e he
      by_cases hb : Bad e
      · simp [P,hb]
      · simpa [P,hb] using hClose e he hb col (h e he)
    _ = ∏ e∈I,orderedClusterColorMass (P e) :=
      orderedClusterColorMass_disjoint_product I Q P hP hQ
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro e _
        unfold orderedClusterColorMass
        positivity
      · intro e he
        by_cases hb : Bad e
        · have hOne : orderedClusterColorMass (P e)=1 := by
            simp [P,hb,orderedClusterColorMass]
          rw [hOne]
          simp [hb,hη]
        · simpa [P,hb] using hAlarm e he hb

end TFIMCKG
