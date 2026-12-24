module

public import TFIMCKG.NewResults.Currents.Uniform

/-!
# Detecting a failure to join using two segment starts

I.2.2, L4562–4566. On each rod mark the visits to the two selected
families. Associate to a start its first later visit, counting the
start itself. This choice depends on the odd edges alone. If a color
is seen on a marked vertex, it is also seen at such a first visit.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {R E : Type} {M : ℕ} {s d : E → R}
  {Q ω : GraphFKEdge R E M → Bool} {a : GraphFKVertex R M → Bool}

theorem allVertical.color_eq {S : Finset R} (h : allVertical S ω)
    (ha : fkColorCompatible (graphFKSrc s) (graphFKDst d) ω a)
    {x y : GraphFKVertex R M} (hx : x.1 ∈ S) (he : x.1 = y.1) : a x = a y := by
  rcases x with ⟨r,i⟩
  rcases y with ⟨u,j⟩
  change r = u at he
  subst u
  have h0 (t : Fin (M+1)) : a (r, t) = a (r, 0) := by
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      rw [← Fin.coeSucc_eq_succ]
      exact (ha (.inr (r,t.castSucc)) (h r hx _)).symm.trans ih
  exact (h0 i).trans (h0 j).symm

private theorem constant_from_start (ha : fkColorCompatible (graphFKSrc s) (graphFKDst d) ω a)
    (r : R) (t : Fin (M+1)) :
    ∃ k ≤ t, segmentStart (r,k) ω ∧ ∀ i, k ≤ i → i ≤ t → a (r,i) = a (r,t) := by
  induction t using Fin.induction with
  | zero => exact ⟨0,le_rfl,Or.inl rfl,fun i _ hi => by rw [Fin.le_zero_iff.mp hi]⟩
  | succ t ih =>
    by_cases h : ω (.inr (r,t.castSucc)) = true
    · obtain ⟨k,hk,hs,hc⟩ := ih
      refine ⟨k,hk.trans Fin.castSucc_lt_succ.le,hs,fun i hi hi' => ?_⟩
      rcases hi'.eq_or_lt with he|hl
      · rw [he]
      rw [hc i hi (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hl)),← Fin.coeSucc_eq_succ]
      exact ha (.inr (r,t.castSucc)) h
    · refine ⟨t.succ,le_rfl,Or.inr ?_, fun i hi hi' => by rw [le_antisymm hi' hi]⟩
      change ω (.inr (r,t.succ-1)) = false
      rw [← Fin.coeSucc_eq_succ, add_sub_cancel_right]
      exact Bool.eq_false_iff.mpr h

variable (F : GraphFKVertex R M → Prop)

def visitTimes (x : GraphFKVertex R M) :=
  Finset.univ.filter fun t => x.2 ≤ t ∧ F (x.1,t)

def firstVisit (x : GraphFKVertex R M) : GraphFKVertex R M :=
  (x.1, if h : (visitTimes F x).Nonempty then (visitTimes F x).min' h else x.2)

theorem firstVisit_spec {r : R} {k t : Fin (M+1)} (hk : k ≤ t) (ht : F (r,t)) :
    F (firstVisit F (r,k)) ∧ k ≤ (firstVisit F (r,k)).2 ∧ (firstVisit F (r,k)).2 ≤ t := by
  have hm : t ∈ visitTimes F (r,k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,ht⟩
  have hn : (visitTimes F (r,k)).Nonempty := ⟨_,hm⟩
  have h := (Finset.mem_filter.mp ((visitTimes F (r,k)).min'_mem hn)).2
  simp only [firstVisit, dite_eq_left hn]
  exact ⟨h.2,h.1,Finset.min'_le _ _ hm⟩

theorem exists_firstVisit_start (ha : fkColorCompatible (graphFKSrc s) (graphFKDst d) ω a)
    (x : GraphFKVertex R M) (hx : F x) :
    ∃ y, y.1 = x.1 ∧ segmentStart y ω ∧ F (firstVisit F y) ∧ a (firstVisit F y) = a x := by
  rcases x with ⟨r,t⟩
  obtain ⟨k,hk,hs,hc⟩ := constant_from_start ha r t
  obtain ⟨h₁,h₂,h₃⟩ := firstVisit_spec F hk hx
  exact ⟨(r,k), rfl, hs, h₁, hc _ h₂ h₃⟩

variable (s d Q)

def HitsMarked (T : Finset R) :=
  ∀ x, F x → ∃ y, F y ∧ y.1 ∈ T ∧ fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) Q x y

def joinedMarks (ω : GraphFKEdge R E M → Bool) :=
  ∀ a, fkColorCompatible (graphFKSrc s) (graphFKDst d) Q a →
    fkColorCompatible (graphFKSrc s) (graphFKDst d) ω a →
    ∀ x, F x → ∀ y, F y → a x = a y

def joinedPair (x y : GraphFKVertex R M) (ω : GraphFKEdge R E M → Bool) :=
  ∀ a, fkColorCompatible (graphFKSrc s) (graphFKDst d) Q a →
    fkColorCompatible (graphFKSrc s) (graphFKDst d) ω a →
    F x → F y → a x = a y

def PairTrials (b : ℕ) :=
  ∀ x y : GraphFKVertex R M, ∀ U : Finset R, U.card < b →
    ∃ S : Finset R, S.card ≤ 2 ∧ Disjoint S U ∧
      ∀ ω, allVertical S ω → joinedPair s d Q F x y ω

variable {F s d Q}

theorem HitsMarked.detect {T : Finset R} (ht : HitsMarked s d Q F T)
    (ω) (h : ¬ joinedMarks s d Q F ω) :
    ∃ x y : GraphFKVertex R M, x.1 ∈ T ∧ y.1 ∈ T ∧ x ≠ y ∧
      segmentStart x ω ∧ segmentStart y ω ∧
      ¬joinedPair s d Q F (firstVisit F x) (firstVisit F y) ω := by
  unfold joinedMarks at h
  push Not at h
  obtain ⟨a,hq,ha,x,hx,y,hy,hne⟩ := h
  have hw (z) (hz : F z) : ∃ w, w.1 ∈ T ∧ segmentStart w ω ∧
      F (firstVisit F w) ∧ a (firstVisit F w) = a z := by
    obtain ⟨v,hv,hi,hc⟩ := ht z hz
    obtain ⟨w,hw,hs,hf,he⟩ := exists_firstVisit_start F ha v hv
    exact ⟨w,hw.symm ▸ hi,hs,hf,he.trans (fkIntrinsicConnected_color_eq hq hc).symm⟩
  obtain ⟨u,hu,hu',fu,eu⟩ := hw x hx
  obtain ⟨v,hv,hv',fv,ev⟩ := hw y hy
  have hne' : a (firstVisit F u) ≠ a (firstVisit F v) := by rwa [eu,ev]
  exact ⟨u,v,hu,hv,fun e => hne' (e ▸ rfl),hu',hv',fun hj => hne' (hj a hq ha fu fv)⟩

theorem HitsMarked.force [DecidableEq R] {T : Finset R} {b : ℕ}
    (ht : HitsMarked s d Q F T) (hb : T.card ≤ 2*b) (hp : PairTrials s d Q F b) :
    ∃ S : Finset R, S.card ≤ 6*b ∧ ∀ ω, allVertical S ω → joinedMarks s d Q F ω := by
  by_cases he : ∃ z, F z
  case neg =>
    exact ⟨∅,by simp,fun _ _ _ _ _ x hx => (he ⟨x,hx⟩).elim⟩
  obtain ⟨z,hz⟩ := he
  obtain ⟨u,_,hu,_⟩ := ht z hz
  have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨u.1,hu⟩)
  choose S hS _ hs using fun r : R =>
    hp (firstVisit F (r,0)) z ∅ (by rw [Finset.card_empty]; omega)
  let A := T ∪ T.biUnion S
  have ha : A.card ≤ 6*b := by
    have h₁ := Finset.card_union_le T (T.biUnion S)
    have h₂ := Finset.card_biUnion_le_card_mul T S 2 (fun r _ => hS r)
    unfold A
    omega
  refine ⟨A,ha,fun ω hw a hq hc x hx y hy => ?_⟩
  have hall (v) (hv : F v) : a v = a z := by
    obtain ⟨⟨r,t⟩,hf,hr,he⟩ := ht v hv
    change r ∈ T at hr
    have hr' : r ∈ A := Finset.mem_union_left _ hr
    have hw' : allVertical (S r) ω := fun i hi =>
      hw i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hr,hi⟩))
    exact (fkIntrinsicConnected_color_eq hq he).trans
      ((hw.color_eq hc (x := (r,t)) (y := firstVisit F (r,0)) hr' rfl).trans
        (hs r ω hw' a hq hc (firstVisit_spec F (Fin.zero_le t) hf).1 hz))
  exact (hall _ hx).trans (hall _ hy).symm

theorem RodSuccess.join [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]
    {g c : ℝ} {μ : (GraphFKEdge R E M → Bool) → ℝ} {T : Finset R} {b : ℕ}
    (hc : RodSuccess g c) (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (ht : HitsMarked s d Q F T) (hb : T.card ≤ 2*b) (hp : PairTrials s d Q F b) :
    c * (∑ ω, μ ω) ≤ orderedMeasuredEventMass μ (joinedMarks s d Q F) :=
  hc hμ hf T b hb _ (fun x y => joinedPair s d Q F (firstVisit F x) (firstVisit F y))
    (ht.force hb hp) (fun _ _ => hp _ _) ht.detect

end TFIMCKG
