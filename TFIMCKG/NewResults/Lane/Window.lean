module

public import TFIMCKG.NewResults.Lane.Place
public import TFIMCKG.NewResults.Lane.Strip
public import TFIMCKG.NewResults.Anchor.Span

/-!
# Physical passages in a translated window

Appendix J.8.3, p. 136, L5314–5318. A component confined to the open
window has a single-valued lift in each coordinate. Thus a long signed
walk forces an exit, even when its endpoints coincide on the torus.
The walk to the first boundary point stays in the closed window.
-/

public section
namespace TFIMCKG.Lane
open Glue

variable {L M d : ℕ} [NeZero L] {P : CylinderShape L L M}
  {u x y : GraphFKVertex (CylinderVertex L L) M} {a b : ℤ}

-- For a backward traversal it is the destination of the forward label
-- that is known to lie in the open window, so either test must suffice.
private theorem offset_difference (o p : Fin L) (hL : 50*d ≤ L)
    (h : (p-o).val < 20*d ∨ d < (finRotate L p - o).val) :
    ((finRotate L p - o).val : ℤ) - (p-o).val = 1 := by
  have he : (finRotate L p - o).val = ((p-o).val + 1) % L := by
    rw [finRotate_apply,show p + 1 - o = p - o + 1 by abel,
      ← finRotate_apply,finRotate_val_eq_mod]
  have hlt : (p-o).val + 1 < L := by
    by_contra hn
    rw [show (p-o).val + 1 = L by omega,Nat.mod_self] at he
    omega
  rw [he,Nat.mod_eq_of_lt hlt]
  omega

private theorem edge_difference (o : CylinderVertex L L) (i : Bool)
    (hL : 50*d ≤ L) (e : CylinderMeshEdge L L M)
    (h : axis o i (graphFKSrc cylinderSrc e).1 < 20*d ∨
      d < axis o i (graphFKDst cylinderDst e).1) :
    (axis o i (graphFKDst cylinderDst e).1 : ℤ) - axis o i (graphFKSrc cylinderSrc e).1 =
      if i then verticalStep e else horizontalStep e := by
  cases i <;> rcases e with ⟨p|p,t⟩|p
  · exact offset_difference o.1 p.1 hL h
  · exact sub_self _
  · exact sub_self _
  · exact sub_self _
  · exact offset_difference o.2 p.2 hL h
  exact sub_self _

-- Keep a fixed reference vertex u. Reversal and concatenation both
-- preserve the information that the new start lies in its component.
private theorem confined_difference (o : CylinderVertex L L) (i : Bool)
    (hL : 50*d ≤ L) (hp : PhysicalWalk P x y a b)
    (hc : ∀ v, fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u v →
      axis o i v.1 < 20*d)
    (hx : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u x) :
    (axis o i y.1 : ℤ) - axis o i x.1 = if i then b else a := by
  induction hp with
  | bond e _ => exact edge_difference o i hL e (.inl (hc _ hx))
  | nil => simp
  | rev p ih =>
    rw [← neg_sub,ih (.trans _ _ _ hx (.symm _ _ p.connected))]
    split <;> rfl
  | append p _ ih ik =>
    have h := ih hx
    have k := ik (.trans _ _ _ hx p.connected)
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h k ⊢ <;> omega

private theorem step_closed (o : CylinderVertex L L) (i : Bool)
    (hL : 50*d ≤ L) {e : CylinderMeshEdge L L M}
    (he : Step (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P x y e)
    (hx : d < axis o i x.1 ∧ axis o i x.1 < 20*d) :
    d ≤ axis o i y.1 ∧ axis o i y.1 ≤ 20*d := by
  have hbit : (if i then verticalStep e else horizontalStep e) = 0 ∨
      (if i then verticalStep e else horizontalStep e) = 1 := by
    cases i <;> rcases e with ⟨p|p,t⟩|p <;> first | exact .inl rfl | exact .inr rfl
  rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← edge_difference o i hL e (.inl hx.2)] at hbit
    omega
  rw [← edge_difference o i hL e (.inr hx.1)] at hbit
  omega

/-- A macroscopic signed walk starting in the central cell gives a
physical passage straddling one of two prescribed longitudinal offsets.
The selected orientation and the two endpoints may depend on the walk. -/
theorem window {L M d : ℕ} [NeZero L] (o : CylinderVertex L L) (hd : 1 ≤ d)
    (hL : 50*d ≤ L) {P : CylinderShape L L M}
    {u v : GraphFKVertex (CylinderVertex L L) M} {a b : ℤ}
    (hp : PhysicalWalk P u v a b) (hr : (20*d : ℕ) ≤ max |a| |b|)
    (ho : ∀ i : Bool, 10*d ≤ axis o i u.1 ∧ axis o i u.1 < 11*d) :
    ∃ (i : Bool) (k : ℕ), (k = 5*d ∨ k = 15*d) ∧
      ∃ p q : GraphFKVertex (CylinderVertex L L) M,
        axis o i p.1 + 3*d ≤ k ∧ k+2*d ≤ axis o i q.1 ∧
        Glue.Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P
          (Prod.fst ⁻¹' box (axis o i) (axis o (!i)) d (20*d) d (20*d)) p q := by
  let B : Set (GraphFKVertex (CylinderVertex L L) M) :=
    {w | ∀ i : Bool, d < axis o i w.1 ∧ axis o i w.1 < 20*d}
  have hu : u ∈ B := by
    intro i
    obtain ⟨hl,hh⟩ := ho i
    exact ⟨(lt_mul_of_one_lt_left hd (show 1 < (10 : ℕ) by decide)).trans_le hl,by omega⟩
  have hex : ∃ w, fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u w ∧
      w ∉ B := by
    by_contra hn
    have hc (w) (hw : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u w) :
        w ∈ B := by_contra fun h => hn ⟨w,hw,h⟩
    have hsmall (i : Bool) : |(if i then b else a)| < (20*d : ℕ) := by
      rw [← confined_difference o i hL hp (u := u) (fun w h => (hc w h i).2) (.refl _)]
      exact Int.abs_sub_lt_of_lt_lt (hu i).2 (hc v hp.connected i).2
    exact (not_lt.mpr hr) (max_lt (hsmall false) (hsmall true))
  obtain ⟨w,hw,hw'⟩ := hex
  obtain ⟨e,r,t,hur,he,_,ht⟩ := (Via.univ_iff.mpr hw).first (H := B) hu hw'
  have hc (i : Bool) : d ≤ axis o i t.1 ∧ axis o i t.1 ≤ 20*d :=
    step_closed o i hL he (hur.right.2 i)
  obtain ⟨i,hi⟩ := not_forall.mp ht
  let H : Set (GraphFKVertex (CylinderVertex L L) M) :=
    Prod.fst ⁻¹' box (axis o i) (axis o (!i)) d (20*d) d (20*d)
  have hsub : Set.univ ∩ B ⊆ H := fun _ h =>
    ⟨(h.2 i).1.le,(h.2 i).2.le,(h.2 (!i)).1.le,(h.2 (!i)).2.le⟩
  have ht' : t ∈ H := ⟨(hc i).1,(hc i).2,hc (!i)⟩
  have hpath := (hur.mono hsub).trans (he.via (hsub hur.right) ht')
  obtain ⟨hl,hh⟩ := ho i
  rcases (show axis o i t.1 ≤ d ∨ 20*d ≤ axis o i t.1 by omega) with h|h
  · exact ⟨i,5*d,Or.inl rfl,t,u,by omega,by omega,hpath.symm⟩
  exact ⟨i,15*d,Or.inr rfl,u,t,by omega,by omega,hpath⟩

end TFIMCKG.Lane
