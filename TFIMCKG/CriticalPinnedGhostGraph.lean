module
public import TFIMCKG.CriticalGhostPin

/-! A permanent pinned ghost is represented by the Trotter projection of
a single extra site onto its plus state at every mesh time. The additional
ghost time bonds contribute only a common scalar. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology
variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def ghostFieldGraphSrc (s : E → V) (h : H → V) : E ⊕ H → V ⊕ Unit :=
  Sum.elim (Sum.inl ∘ s) (Sum.inl ∘ h)

def ghostFieldGraphDst (d : E → V) : E ⊕ H → V ⊕ Unit :=
  Sum.elim (Sum.inl ∘ d) (fun _ => .inr ())

def liftGhostTimeConfig {M : ℕ} (a : GhostTrotterVertex V M → Bool) :
    GraphFKVertex (V ⊕ Unit) M → Bool
  | (.inl x,t) => a (.inl (x,t))
  | (.inr _,_) => a (.inr ())

theorem ghost_pinnedMesh_extra_scalar (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (a : GhostTrotterVertex V M → Bool) :
    fkSpinWeight (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
       (graphFKCoupling M (Sum.elim J B) g) (liftGhostTimeConfig a) =
      Real.exp (((M : ℝ)+1) * trotterTemporalIsing (g / ((M : ℝ)+1))) *
        fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d)
          (ghostTrotterStrength (V := V) M J g B) a := by
  let src := graphFKSrc (M := M) (ghostFieldGraphSrc s h)
  let dst := graphFKDst (M := M) (ghostFieldGraphDst (H:=H) d)
  let W := graphFKCoupling (V := V ⊕ Unit) M (Sum.elim J B) g
  let sa := liftGhostTimeConfig a
  let P (z : GraphFKEdge (V ⊕ Unit) (E ⊕ H) M) :=
    Real.exp (W z * spin (sa (src z)) * spin (sa (dst z)))
  have hs : (∏ z : (E ⊕ H) × Fin (M+1), P (.inl z)) =
      (∏ z : E × Fin (M+1), P (.inl (.inl z.1,z.2))) *
        ∏ z : H × Fin (M+1), P (.inl (.inr z.1,z.2)) := by
    let e := Equiv.sumProdDistrib E H (Fin (M+1))
    let F : (E × Fin (M+1)) ⊕ (H × Fin (M+1)) → ℝ :=
      Sum.elim (fun z => P (.inl (.inl z.1,z.2))) (fun z => P (.inl (.inr z.1,z.2)))
    calc
      _ = ∏ z, F z := Fintype.prod_equiv e _ _ (by rintro (⟨i|i,t⟩) <;> rfl)
      _ = _ := Fintype.prod_sum_type F
  have ht : (∏ z : (V ⊕ Unit) × Fin (M+1), P (.inr z)) =
      (∏ z : V × Fin (M+1), P (.inr (.inl z.1,z.2))) *
        ∏ z : Unit × Fin (M+1), P (.inr (.inr z.1,z.2)) := by
    let e := Equiv.sumProdDistrib V Unit (Fin (M+1))
    let F : (V × Fin (M+1)) ⊕ (Unit × Fin (M+1)) → ℝ :=
      Sum.elim (fun z => P (.inr (.inl z.1,z.2))) (fun z => P (.inr (.inr z.1,z.2)))
    calc
      _ = ∏ z, F z := Fintype.prod_equiv e _ _ (by rintro (⟨i|i,t⟩) <;> rfl)
      _ = _ := Fintype.prod_sum_type F
  have hlast : (∏ z : Unit × Fin (M+1), P (.inr (.inr z.1,z.2))) =
        Real.exp (((M : ℝ)+1) * trotterTemporalIsing (g / ((M : ℝ)+1))) := by
    have hval (z : Unit × Fin (M+1)) :
        P (.inr (.inr z.1,z.2)) =
          Real.exp (trotterTemporalIsing (g / ((M : ℝ)+1))) := by
      dsimp only [P,W,graphFKCoupling,src, dst,graphFKSrc,graphFKDst,sa,liftGhostTimeConfig]
      rw [Nat.cast_add, Nat.cast_one]
      cases hz : a (.inr ()) <;> simp_all [spin]
    simp_rw [hval]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit,
      Fintype.card_fin, one_mul, ← Real.exp_nat_mul]
    push_cast
    rfl
  let Q (z : GhostTrotterEdge V E H M) :=
    Real.exp (ghostTrotterStrength (V:=V) M J g B z *
      spin (a (ghostTrotterSrc s h z)) * spin (a (ghostTrotterDst d z)))
  change (∏ z, P z) = _ * ∏ z, Q z
  rw [Fintype.prod_sum_type, hs, ht, hlast, Fintype.prod_sum_type (f := Q)]
  rw [Fintype.prod_sum_type (f := fun z : GraphFKEdge V E M => Q (.inl z))]
  have he (z : E × Fin (M+1)) : P (.inl (.inl z.1,z.2)) = Q (.inl (.inl z)) := by
    rcases z with ⟨i,t⟩
    rfl
  have hv (z : V × Fin (M+1)) : P (.inr (.inl z.1,z.2)) = Q (.inl (.inr z)) := by
    rcases z with ⟨i,t⟩
    rfl
  have hh (z : H × Fin (M+1)) : P (.inl (.inr z.1,z.2)) = Q (.inr z) := by
    rcases z with ⟨i,t⟩
    simp only [P,W,graphFKCoupling,src,dst,sa,ghostFieldGraphSrc,ghostFieldGraphDst,
      graphFKSrc,graphFKDst,ghostTrotterSrc,ghostTrotterDst,liftGhostTimeConfig,Q,
      ghostTrotterStrength,Sum.elim_inr,Function.comp_apply,Nat.cast_add,Nat.cast_one]
  simp_rw [he,hv,hh]
  ring

abbrev permanentGhostPlus (V : Type*) (M : ℕ) :=
  {a : GhostTrotterVertex V M → Bool // a (.inr ()) = true}

abbrev extraGraphGhostSet (V : Type*) : Finset (V ⊕ Unit) := {Sum.inr ()}

abbrev extraGraphPinnedPlus (V : Type*) (M : ℕ) :=
  {a : GraphFKVertex (V ⊕ Unit) M → Bool //
      fkPins (graphPinColumns M (∅ : Finset (V ⊕ Unit)))
        (graphPinColumns M (extraGraphGhostSet V)) true a}

def permanentGhostPlusEquiv (V : Type*) (M : ℕ) :
    permanentGhostPlus V M ≃ extraGraphPinnedPlus V M where
  toFun a := ⟨liftGhostTimeConfig a.1, by
    constructor
    · intro x hx
      simp [graphPinColumns] at hx
    · rintro ⟨x,t⟩ hx
      have he : x = Sum.inr () := by
        symm
        simpa [graphPinColumns,extraGraphGhostSet] using hx
      rw [he]
      exact a.2⟩
  invFun a := ⟨(fun
    | .inl (x,t) => a.1 (.inl x,t)
    | .inr _ => true), rfl⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    cases v with
    | inl p => rcases p with ⟨x,t⟩; rfl
    | inr u => cases u; exact a.2.symm
  right_inv a := by
    apply Subtype.ext
    funext r
    rcases r with ⟨x,t⟩
    cases x with
    | inl x => rfl
    | inr u =>
      cases u
      exact (a.2.2 _ (by simp [graphPinColumns,extraGraphGhostSet])).symm

private theorem sumSub {X : Type*} [Fintype X] (P : X → Prop) (f : X → ℝ) :
    (∑ x : X, if P x then f x else 0) = ∑ x : {x // P x}, f x.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f

set_option linter.style.haveILetI false in
set_option maxHeartbeats 900000 in
/-- The extra constant temporal factor cancels in the normalized ghost mean. -/
theorem ghost_pinnedMesh_eq_graphMean (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (x : V) (t : Fin (M+1)) :
    fkFreeAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength (V := V) M J g B) (fun a =>
      if fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) a (.inr ()) (.inl (x,t))
      then 1 else 0) =
    fkPinnedExpectation (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
      (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
      (graphFKCoupling M (Sum.elim J B) g) true (fun a => spin (a (.inl x,t))) := by
  classical
  letI : DecidableEq (GhostTrotterVertex V M) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (GraphFKVertex (V ⊕ Unit) M) := fun a b => Classical.propDecidable (a = b)
  let rSrc := graphFKSrc (M := M) (ghostFieldGraphSrc s h)
  let rDst := graphFKDst (M := M) (ghostFieldGraphDst (H:=H) d)
  let rJ := graphFKCoupling (V:=V⊕Unit) M (Sum.elim J B) g
  let aSrc := ghostTrotterSrc (n:=M) s h
  let aDst := ghostTrotterDst (H:=H) (n:=M) d
  let aJ := ghostTrotterStrength (V:=V) M J g B
  let C := Real.exp (((M : ℝ)+1) * trotterTemporalIsing (g / ((M : ℝ)+1)))
  rw [fk_ghostConnection_eq_plusMean]
  unfold fkPinnedExpectation fkPinnedSpinPartition
  change (∑ a : GhostTrotterVertex V M → Bool,
      if a (.inr ()) = true then spin (a (.inl (x,t))) * fkSpinWeight aSrc aDst aJ a else 0) /
    (∑ a : GhostTrotterVertex V M → Bool, if a (.inr ()) = true then
      fkSpinWeight aSrc aDst aJ a else 0) =
    (∑ r : GraphFKVertex (V ⊕ Unit) M → Bool,
      if fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true r then
        spin (r (.inl x,t)) * fkSpinWeight rSrc rDst rJ r else 0) /
    (∑ r : GraphFKVertex (V ⊕ Unit) M → Bool,
      if fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true r then
        fkSpinWeight rSrc rDst rJ r else 0)
  let ap (a : GhostTrotterVertex V M → Bool) : Prop := a (.inr ()) = true
  let rp (r : GraphFKVertex (V ⊕ Unit) M → Bool) : Prop :=
    fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true r
  have haN := sumSub (X := GhostTrotterVertex V M → Bool) ap
    (fun a => spin (a (.inl (x,t))) * fkSpinWeight aSrc aDst aJ a)
  have haD := sumSub (X := GhostTrotterVertex V M → Bool) ap (fkSpinWeight aSrc aDst aJ)
  have hrN := sumSub (X := GraphFKVertex (V ⊕ Unit) M → Bool) rp
    (fun r => spin (r (.inl x,t)) * fkSpinWeight rSrc rDst rJ r)
  have hrD := sumSub (X := GraphFKVertex (V ⊕ Unit) M → Bool) rp (fkSpinWeight rSrc rDst rJ)
  let e := permanentGhostPlusEquiv V M
  have h (F : (GhostTrotterVertex V M → Bool) → ℝ)
      (G : (GraphFKVertex (V ⊕ Unit) M → Bool) → ℝ)
      (he : ∀ a, G (liftGhostTimeConfig a) = F a) :
      (∑ r : extraGraphPinnedPlus V M, G r.1 * fkSpinWeight rSrc rDst rJ r.1) =
      C * ∑ a : permanentGhostPlus V M, F a.1 * fkSpinWeight aSrc aDst aJ a.1 := by
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    change _ = G (liftGhostTimeConfig a.1) * fkSpinWeight rSrc rDst rJ (liftGhostTimeConfig a.1)
    rw [he, ghost_pinnedMesh_extra_scalar]
    ring
  have hN := h (fun a => spin (a (.inl (x,t)))) (fun r => spin (r (.inl x,t))) (fun _ => rfl)
  have hD := h (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  simp only [one_mul] at hD
  trans
    (∑ a : permanentGhostPlus V M, spin (a.1 (.inl (x,t))) * fkSpinWeight aSrc aDst aJ a.1) /
      (∑ a : permanentGhostPlus V M, fkSpinWeight aSrc aDst aJ a.1)
  · apply congrArg₂ (· / ·)
    · convert haN using 1
      · apply Finset.sum_congr rfl
        intro z _
        by_cases hz : ap z <;> simp_all [ap]
      · exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)
    · convert haD using 1
      · apply Finset.sum_congr rfl
        intro z _
        by_cases hz : ap z <;> simp_all [ap]
      · exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)
  · symm
    calc
      _ = (∑ r : extraGraphPinnedPlus V M, spin (r.1 (.inl x,t)) * fkSpinWeight rSrc rDst rJ r.1) /
        (∑ r : extraGraphPinnedPlus V M, fkSpinWeight rSrc rDst rJ r.1) :=
        by
          apply congrArg₂ (· / ·)
          · convert hrN using 1
            apply Finset.sum_congr (by ext z; simp)
            intro z _
            rfl
          · convert hrD using 1
            apply Finset.sum_congr (by ext z; simp)
            intro z _
            rfl
      _ = _ := by rw [hN,hD,mul_div_mul_left _ _ (Real.exp_pos _).ne']


/-- The exact outer plus ghost means converge to the finite projected
quantum Gibbs means already supplied by the pinned Trotter theorem. -/
theorem ghost_trotterMean_tendsto_pinnedQuantum (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (hg : 0 < g) (x : V) :
    Tendsto (fun M =>
      fkFreeAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength (V:=V) M J g B) (fun a =>
          if fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) a (.inr ()) (.inl (x,0))
          then 1 else 0))
      atTop (𝓝 (graphPinnedQuantumMean (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
       (Sum.elim J B) g ∅ (extraGraphGhostSet V) true (fun a => spin (a (.inl x))))) := by
  simp_rw [ghost_pinnedMesh_eq_graphMean]
  exact graphFKExpectation_tendsto_quantumMean (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    (Sum.elim J B) g hg ∅ (extraGraphGhostSet V) (by simp) true
    (fun a => spin (a (.inl x))) (fun _ => 0)

end TFIMCKG
