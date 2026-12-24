module

public import TFIMCKG.NewResults.Reflection.Intervals

/-!
# Real intervals in the lifted lattice projections

Appendix J.3.2, L4996–5001. Every real intermediate value is
attained at an integer height. During a horizontal step the partner
waits at a vertex. During a simultaneous vertical step both
horizontal coordinates are constant.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid

variable {w h M : ℕ} [NeZero w] {P Q : CylinderShape w h M}
    {x u y v : CylinderVertex w h}
    (A : HorizontalChart P) (B : HorizontalChart Q)

/-- The point at real horizontal coordinate r is a vertex or lies on
an occupied horizontal unit edge of the lift, in row j. -/
def HorizontalChart.onRow (j : Fin h) (r : ℝ) : Prop :=
  ∃ x : CylinderVertex w h, x.2 = j ∧ visitsRod x P ∧
    (r = A.pos x ∨ (usesRowBond P x ∧ (A.pos x : ℝ) ≤ r ∧ r ≤ (A.pos x : ℝ) + 1))

theorem HorizontalChart.onRow_vertex (hx : visitsRod x P) :
    A.onRow x.2 (A.pos x) := ⟨x,rfl,hx,.inl rfl⟩

theorem SyncWalk.real_intermediate (p : SyncWalk P Q x u y v)
    (e : ℝ) (he : e = 1 ∨ e = -1) :
    ∀ q ∈ Set.uIcc ((A.pos x:ℝ) + e * B.pos u) ((A.pos y:ℝ) + e * B.pos v),
      ∃ j r t, A.onRow j r ∧ B.onRow j t ∧ r + e*t = q := by
  induction p with
  | stay hx hu hl =>
    intro q hq
    rw [Set.uIcc_self,Set.mem_singleton_iff] at hq
    exact ⟨_,_,_,A.onRow_vertex hx,hl.symm ▸ B.onRow_vertex hu,hq.symm⟩
  | @left x u hx hu hl =>
    intro q hq
    rw [A.east hx,Int.cast_add,Int.cast_one,Set.mem_uIcc] at hq
    refine ⟨u.2,q-e*B.pos u,_,?_,B.onRow_vertex hu,sub_add_cancel _ _⟩
    refine ⟨x,hl,hx.visits.1,.inr ⟨hx,?_⟩⟩
    rcases hq with h | h <;> constructor <;> linarith only [h.1,h.2]
  | @right x u hx hu hl =>
    intro q hq
    rw [B.east hu,Int.cast_add,Int.cast_one,Set.mem_uIcc] at hq
    refine ⟨x.2,_,e*(q-A.pos x),A.onRow_vertex hx,?_,?_⟩
    · refine ⟨u,hl.symm,hu.visits.1,.inr ⟨hu,?_⟩⟩
      rcases he with rfl | rfl <;> rcases hq with h | h <;> constructor <;> linarith only [h.1,h.2]
    · rcases he with rfl | rfl <;> ring
  | up hx hu hl =>
    intro q hq
    rw [A.north hx,B.north hu,Set.uIcc_self,Set.mem_singleton_iff] at hq
    exact ⟨_,_,_,A.onRow_vertex hx.visits.1,hl.symm ▸ B.onRow_vertex hu.visits.1,hq.symm⟩
  | rev _ ih => rw [Set.uIcc_comm];exact ih
  | @append x u y v z t _ _ ih ij =>
    intro q hq
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := (A.pos y:ℝ) + e * B.pos v) hq with h | h
    · exact ih _ h
    · exact ij _ h

theorem HorizontalChart.paired_real_intervals (hp : ChargedTrace P) (hq : ChargedTrace Q)
    [NeZero h] (hx : visitsRod x P) (hy : visitsRod y P) (e : ℝ) (he : e = 1 ∨ e = -1) :
    ∃ u v, matchedLevel P Q x u ∧ matchedLevel P Q y v ∧
      (∀ q ∈ Set.uIcc ((A.pos x:ℝ) - e * B.pos u) ((A.pos y:ℝ) - e * B.pos v),
        ∃ j r t, A.onRow j r ∧ B.onRow j t ∧ r - e*t = q) ∧
      (∀ q ∈ Set.uIcc ((A.pos x:ℝ) + e * B.pos u) ((A.pos y:ℝ) + e * B.pos v),
        ∃ j r t, A.onRow j r ∧ B.onRow j t ∧ r + e*t = q) := by
  obtain ⟨_,p⟩ := A.join hp hx hy
  obtain ⟨_,_,hn,hr⟩ := hq.odd
  obtain ⟨u,v,r⟩ := p.synchronize_of_odd hx hn hr
  refine ⟨u,v,r.levels.1,r.levels.2,?_,r.real_intermediate A B e he⟩
  have hn' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  simpa only [neg_mul,sub_eq_add_neg] using r.real_intermediate A B (-e) hn'

end TFIMCKG
