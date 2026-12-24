module
public import TFIMCKG.OrderedAnnulusActiveLabels

/-! The physical square radius is 1-Lipschitz on every spatial
mesh bond and unchanged on temporal bonds. An actual inward bond
therefore starts at a noncorner site of the old frontier. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusSiteRadius {N H : ℕ} (c : ℕ × ℕ) (u : OrderedRectSite N H) : ℕ :=
  max (max (u.1.val-c.1) (c.1-u.1.val)) (max (u.2.val-c.2) (c.2-u.2.val))

theorem orderedAnnulusRadius_adjacent {N H : ℕ}
    (c : ℕ × ℕ) (u v : OrderedRectSite N H)
    (h : orderedRectForward u v) :
    orderedAnnulusSiteRadius c u ≤ orderedAnnulusSiteRadius c v+1 ∧
      orderedAnnulusSiteRadius c v ≤ orderedAnnulusSiteRadius c u+1 := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ha' := congrArg Fin.val ha
    unfold orderedAnnulusSiteRadius
    omega
  · have ha' := congrArg Fin.val ha
    unfold orderedAnnulusSiteRadius
    omega

theorem orderedAnnulusRadius_meshEdge {N H M : ℕ}
    (c : ℕ × ℕ) (e : OrderedAnnulusRectEdge N H M) :
    orderedAnnulusSiteRadius c (graphFKSrc orderedRectBondSrc e).1 ≤
      orderedAnnulusSiteRadius c (graphFKDst orderedRectBondDst e).1+1 ∧
    orderedAnnulusSiteRadius c (graphFKDst orderedRectBondDst e).1 ≤
      orderedAnnulusSiteRadius c (graphFKSrc orderedRectBondSrc e).1+1 := by
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · exact orderedAnnulusRadius_adjacent c _ _ (orderedRectBond_forward e)
  · exact ⟨Nat.le_succ _,Nat.le_succ _⟩

def orderedAnnulusNoncorner {N H : ℕ} (c : ℕ × ℕ) (j : ℕ) (u : OrderedRectSite N H) : Prop :=
  let rx := max (u.1.val-c.1) (c.1-u.1.val)
  let ry := max (u.2.val-c.2) (c.2-u.2.val)
  (rx=j ∧ ry<j) ∨ (ry=j ∧ rx<j)

private theorem orderedAnnulusNoncorner_fixed_x {N H : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (u v : OrderedRectSite N H) (h : u.1=v.1)
    (hu : orderedAnnulusSiteRadius c u=j) (hv : orderedAnnulusSiteRadius c v<j) :
    orderedAnnulusNoncorner c j u := by
  let rx := max (u.1.val-c.1) (c.1-u.1.val)
  let ry := max (u.2.val-c.2) (c.2-u.2.val)
  have hx : rx < j := by
    unfold rx
    rw [h]
    exact (le_max_left _ _).trans_lt hv
  change max rx ry=j at hu
  change (rx=j ∧ ry<j) ∨ (ry=j ∧ rx<j)
  exact Or.inr ⟨by omega,hx⟩

private theorem orderedAnnulusNoncorner_fixed_y {N H : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (u v : OrderedRectSite N H) (h : u.2=v.2)
    (hu : orderedAnnulusSiteRadius c u=j) (hv : orderedAnnulusSiteRadius c v<j) :
    orderedAnnulusNoncorner c j u := by
  let rx := max (u.1.val-c.1) (c.1-u.1.val)
  let ry := max (u.2.val-c.2) (c.2-u.2.val)
  have hy : ry < j := by
    unfold ry
    rw [h]
    exact (le_max_right _ _).trans_lt hv
  change max rx ry=j at hu
  change (rx=j ∧ ry<j) ∨ (ry=j ∧ rx<j)
  exact Or.inl ⟨by omega,hy⟩

theorem orderedAnnulusInward_noncorner {N H M : ℕ}
    (c : ℕ × ℕ) (j : ℕ) (e : OrderedAnnulusRectEdge N H M)
    (u v : OrderedAnnulusRectVertex N H M)
    (hInc : (graphFKSrc orderedRectBondSrc e=u ∧ graphFKDst orderedRectBondDst e=v) ∨
      (graphFKDst orderedRectBondDst e=u ∧ graphFKSrc orderedRectBondSrc e=v))
    (hu : orderedAnnulusSiteRadius c u.1 = j) (hv : orderedAnnulusSiteRadius c v.1 < j) :
    orderedAnnulusNoncorner c j u.1 := by
  have aux (x y : OrderedRectSite N H) (h : orderedRectForward x y ∨ orderedRectForward y x)
      (hx : orderedAnnulusSiteRadius c x=j) (hy : orderedAnnulusSiteRadius c y<j) :
      orderedAnnulusNoncorner c j x := by
    rcases h with (⟨h,_⟩|⟨h,_⟩)|(⟨h,_⟩|⟨h,_⟩)
    · exact orderedAnnulusNoncorner_fixed_x c j x y h hx hy
    · exact orderedAnnulusNoncorner_fixed_y c j x y h hx hy
    · exact orderedAnnulusNoncorner_fixed_x c j x y h.symm hx hy
    · exact orderedAnnulusNoncorner_fixed_y c j x y h.symm hx hy
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · apply aux _ _ _ hu hv
    rcases hInc with ⟨hs,hd⟩|⟨hd,hs⟩
    · have hs' : orderedRectBondSrc e = u.1 := congrArg Prod.fst hs
      have hd' : orderedRectBondDst e = v.1 := congrArg Prod.fst hd
      rw [← hs',← hd']
      exact Or.inl (orderedRectBond_forward e)
    · have hs' : orderedRectBondSrc e = v.1 := congrArg Prod.fst hs
      have hd' : orderedRectBondDst e = u.1 := congrArg Prod.fst hd
      rw [← hs',← hd']
      exact Or.inr (orderedRectBond_forward e)
  · have hEq : u.1 = v.1 := by
      rcases hInc with ⟨hs,hd⟩|⟨hd,hs⟩
      · have hu' : x=u.1 := congrArg Prod.fst hs
        have hv' : x=v.1 := congrArg Prod.fst hd
        exact hu'.symm.trans hv'
      · have hu' : x=u.1 := congrArg Prod.fst hd
        have hv' : x=v.1 := congrArg Prod.fst hs
        exact hu'.symm.trans hv' 
    rw [← hEq,hu] at hv
    exact False.elim (Nat.lt_irrefl j hv)

end TFIMCKG
