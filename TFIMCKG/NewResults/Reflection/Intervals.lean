module

public import TFIMCKG.NewResults.Reflection.Chart
public import TFIMCKG.NewResults.Reflection.Witness

/-!
# The two intervals in the comparison of vertical lifts

Appendix J.3.2, L4996–5001. Each synchronized move changes either
signed sum by zero or one in absolute value. The two intervals use
the same endpoint pairs. The shift is chosen only afterwards.
-/

public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {P Q : CylinderShape w h M}
    {x u y v : CylinderVertex w h}

private theorem step_intermediate (f : CylinderVertex w h → CylinderVertex w h → ℤ)
    (h₁ : matchedLevel P Q x u) (h₂ : matchedLevel P Q y v)
    (he : f y v - f x u = 1 ∨ f y v - f x u = -1 ∨ f y v - f x u = 0)
    (q : ℤ) (hq : q ∈ Set.uIcc (f x u) (f y v)) :
    ∃ z t, matchedLevel P Q z t ∧ f z t = q := by
  rw [Set.mem_uIcc] at hq
  rcases (by omega : f x u = q ∨ f y v = q) with h | h
  · exact ⟨x,u,h₁,h⟩
  · exact ⟨y,v,h₂,h⟩

variable [NeZero w] (A : HorizontalChart P) (B : HorizontalChart Q)

theorem SyncWalk.intermediate (p : SyncWalk P Q x u y v)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∀ q ∈ Set.uIcc (A.pos x + e * B.pos u) (A.pos y + e * B.pos v),
      ∃ z t, matchedLevel P Q z t ∧ A.pos z + e * B.pos t = q := by
  let f (z t) := A.pos z + e * B.pos t
  induction p with
  | stay hx hu hl =>
    exact step_intermediate f ⟨hx,hu,hl⟩ ⟨hx,hu,hl⟩ (by simp)
  | left hx hu hl =>
    exact step_intermediate f ⟨hx.visits.1,hu,hl⟩ ⟨hx.visits.2,hu,hl⟩
      (by unfold f; rw [A.east hx]; omega)
  | right hx hu hl =>
    exact step_intermediate f ⟨hx,hu.visits.1,hl⟩ ⟨hx,hu.visits.2,hl⟩
      (by unfold f; rw [B.east hu,mul_add,mul_one]; omega)
  | up hx hu hl =>
    obtain ⟨ha,hb⟩ := (SyncWalk.up hx hu hl).levels
    exact step_intermediate f ha hb (by simp [f,A.north hx,B.north hu])
  | rev _ ih => rw [Set.uIcc_comm];exact ih
  | @append x u y v z t _ _ ih ij =>
    intro q hq
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := f y v) hq with h | h
    · exact ih _ h
    · exact ij _ h

theorem HorizontalChart.paired_intervals (hp : ChargedTrace P) (hq : ChargedTrace Q)
    [NeZero h] (hx : visitsRod x P) (hy : visitsRod y P)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ u v, matchedLevel P Q x u ∧ matchedLevel P Q y v ∧
      (∀ q ∈ Set.uIcc (A.pos x - e * B.pos u) (A.pos y - e * B.pos v),
        ∃ z t, matchedLevel P Q z t ∧ A.pos z - e * B.pos t = q) ∧
      (∀ q ∈ Set.uIcc (A.pos x + e * B.pos u) (A.pos y + e * B.pos v),
        ∃ z t, matchedLevel P Q z t ∧ A.pos z + e * B.pos t = q) := by
  obtain ⟨_,p⟩ := A.join hp hx hy
  obtain ⟨_,_,hn,hr⟩ := hq.odd
  obtain ⟨u,v,r⟩ := p.synchronize_of_odd hx hn hr
  exact ⟨u,v,r.levels.1,r.levels.2,by
    simpa only [neg_mul,sub_eq_add_neg] using r.intermediate A B (-e) (by omega),
    r.intermediate A B e he⟩

end TFIMCKG
