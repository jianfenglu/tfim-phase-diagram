module
public import TFIMCKG.CriticalPeriodicExit
public import TFIMCKG.OrderedGraphTrotter

/-! An exact time-rotation identity for a finite Trotter mesh with one
permanent ghost vertex and an arbitrary collection of static field bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

abbrev GhostTrotterVertex (V : Type*) (n : ℕ) := (V × Fin (n+1)) ⊕ Unit
abbrev GhostTrotterEdge (V E H : Type*) (n : ℕ) :=
  GraphFKEdge V E n ⊕ (H × Fin (n+1))

def ghostTrotterSrc {n : ℕ} (s : E → V) (h : H → V) :
    GhostTrotterEdge V E H n → GhostTrotterVertex V n
  | .inl e => .inl (graphFKSrc s e)
  | .inr (x,t) => .inl (h x,t)

def ghostTrotterDst {n : ℕ} (d : E → V) :
    GhostTrotterEdge V E H n → GhostTrotterVertex V n
  | .inl e => .inl (graphFKDst d e)
  | .inr _ => .inr ()

def ghostTrotterStrength (n : ℕ) (J : E → ℝ) (g : ℝ) (B : H → ℝ) :
    GhostTrotterEdge V E H n → ℝ
  | .inl e => graphFKCoupling n J g e
  | .inr (x,_) => B x / ((n : ℝ)+1)

private def shiftGhostVertex {n : ℕ} (k : Fin (n+1)) : GhostTrotterVertex V n ≃ GhostTrotterVertex V n :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.addRight k)) (Equiv.refl Unit)

private def shiftGhostEdge {n : ℕ} (k : Fin (n+1)) : GhostTrotterEdge V E H n ≃ GhostTrotterEdge V E H n :=
  let t := Equiv.addRight k
  Equiv.sumCongr (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl E) t)
    (Equiv.prodCongr (Equiv.refl V) t)) (Equiv.prodCongr (Equiv.refl H) t)

omit [Fintype V] [Fintype E] [Fintype H] in
private theorem shiftGhostSrc {n : ℕ} (s : E → V) (h : H → V)
    (k : Fin (n+1)) (e : GhostTrotterEdge V E H n) :
    ghostTrotterSrc s h (shiftGhostEdge k e) = shiftGhostVertex k (ghostTrotterSrc s h e) := by
  rcases e with ((⟨x,t⟩|⟨x,t⟩)|⟨x,t⟩) <;> rfl

omit [Fintype V] [Fintype E] [Fintype H] in
private theorem shiftGhostDst {n : ℕ} (d : E → V)
    (k : Fin (n+1)) (e : GhostTrotterEdge V E H n) :
    ghostTrotterDst d (shiftGhostEdge k e) = shiftGhostVertex k (ghostTrotterDst d e) := by
  rcases e with ((⟨x,t⟩|⟨x,t⟩)|⟨x,t⟩)
  · rfl
  · change Sum.inl (x,t+k+1) = Sum.inl (x,t+1+k)
    rw [add_right_comm]
  · rfl

omit [Fintype V] [Fintype E] [Fintype H] in
private theorem shiftGhostStrength {n : ℕ} (J : E → ℝ) (g : ℝ) (B : H → ℝ)
    (k : Fin (n+1)) (e : GhostTrotterEdge V E H n) :
    ghostTrotterStrength n J g B (shiftGhostEdge k e) = ghostTrotterStrength n J g B e := by
  rcases e with ((⟨x,t⟩|⟨x,t⟩)|⟨x,t⟩) <;> rfl

/-- The actual finite FK ghost connectivity is independent of which
time slice is tested. No limit or translation of a spatial domain is assumed. -/
theorem ghostTrotterConnection_eq_timeZero (n : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (g : ℝ) (B : H → ℝ) (x : V) (k : Fin (n+1)) :
    let src := ghostTrotterSrc (n := n) s h
    let dst := ghostTrotterDst (H := H) (n := n) d
    let P := ghostTrotterStrength (V := V) n J g B
    fkFreeAverage src dst P (fun a =>
        if fkIntrinsicConnected src dst a (.inr ()) (.inl (x,k)) then 1 else 0) =
      fkFreeAverage src dst P (fun a =>
        if fkIntrinsicConnected src dst a (.inr ()) (.inl (x,0)) then 1 else 0) := by
  let src := ghostTrotterSrc (n := n) s h
  let dst := ghostTrotterDst (H := H) (n := n) d
  let P := ghostTrotterStrength (V := V) n J g B
  let ev : GhostTrotterVertex V n ≃ _ := shiftGhostVertex k
  let ee : GhostTrotterEdge V E H n ≃ _ := shiftGhostEdge k
  let c := (Equiv.arrowCongr ev (Equiv.refl Bool)).symm
  have hc (a : GhostTrotterVertex V n → Bool) (z : GhostTrotterVertex V n) : c a z = a (ev z) := rfl
  have hw (a : GhostTrotterVertex V n → Bool) :
      fkSpinWeight src dst P (c a) = fkSpinWeight src dst P a := by
    unfold fkSpinWeight
    refine Fintype.prod_equiv ee _ _ fun e => ?_
    simp only [hc, src, dst, P, ee, ev, shiftGhostSrc, shiftGhostDst, shiftGhostStrength]
  have hgh : ev (.inr ()) = .inr () := rfl
  have htime : ev (.inl (x,0)) = .inl (x,k) := by simp [ev, shiftGhostVertex]
  dsimp only
  rw [← fkFreeSpin_twoPoint_eq_connection, ← fkFreeSpin_twoPoint_eq_connection]
  congr 1
  have he := Fintype.sum_equiv c
    (fun a : GhostTrotterVertex V n → Bool =>
      (spin (a (.inr ())) * spin (a (.inl (x,k)))) * fkSpinWeight src dst P a)
    (fun a : GhostTrotterVertex V n → Bool =>
      (spin (a (.inr ())) * spin (a (.inl (x,0)))) * fkSpinWeight src dst P a)
    (fun a => by simp only [hc,hgh,htime,hw])
  convert he using 1 <;>
    apply Finset.sum_congr (by ext a; simp) <;> intro a _ <;> rfl

end TFIMCKG
