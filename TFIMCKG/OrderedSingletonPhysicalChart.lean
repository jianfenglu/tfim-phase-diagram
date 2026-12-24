module
public import TFIMCKG.OrderedAmbientGibbsPadding

/-! Exact singleton split of the physical open square. Deleting the
chosen rod exposes at most its four original incident bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {R : ℕ}

def orderedSingletonRectCore (x : Site (2*R+1)) : Site (2*R+1)→Prop :=
  orderedRectInside x.1.val x.1.val x.2.val x.2.val

theorem orderedSingletonRectCore_iff (x y : Site (2*R+1)) :
    orderedSingletonRectCore x y ↔ y=x := by
  unfold orderedSingletonRectCore orderedRectInside
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact Prod.ext (Fin.ext (le_antisymm h₂ h₁)) (Fin.ext (le_antisymm h₄ h₃))
  · rintro rfl
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

abbrev OrderedSingletonSite (x : Site (2*R+1)) :=
  OrderedRectCore (orderedSingletonRectCore x)

abbrev OrderedSingletonOutside (x : Site (2*R+1)) :=
  OrderedRectOuter (orderedSingletonRectCore x)

def orderedSingletonSelected (x : Site (2*R+1)) : OrderedSingletonSite x :=
  ⟨x,(orderedSingletonRectCore_iff x x).mpr rfl⟩

instance (x : Site (2*R+1)) : Subsingleton (OrderedSingletonSite x) := by
  constructor
  intro p q
  exact Subtype.ext (((orderedSingletonRectCore_iff _ _).mp p.property).trans
    ((orderedSingletonRectCore_iff _ _).mp q.property).symm)

instance (x : Site (2*R+1)) : Nonempty (OrderedSingletonSite x) :=
  ⟨orderedSingletonSelected x⟩

theorem orderedSingletonOutside_nonempty (x : Site (2*R+1)) (h : 0<R) :
    Nonempty (OrderedSingletonOutside x) := by
  have hne : ((0,0):Site (2*R+1)) ≠ (Fin.last (2*R),0) := by
    intro he
    have hz := congrArg (fun z : Site (2*R+1)=>z.1.val) he
    simp only [Fin.val_zero,Fin.val_last] at hz
    omega
  by_cases hx : x=(0,0)
  · exact ⟨⟨(Fin.last (2*R),0),fun hy=>hne (hx.symm.trans
      ((orderedSingletonRectCore_iff _ _).mp hy).symm)⟩⟩
  · exact ⟨⟨(0,0),fun hy=>hx ((orderedSingletonRectCore_iff _ _).mp hy).symm⟩⟩

instance (x : Site (2*R+1)) : IsEmpty (OrderedRectInsideBond (orderedSingletonRectCore x)) := by
  constructor
  intro e
  have hs := (orderedSingletonRectCore_iff x _).mp (orderedRectInnerSrc e).property
  have hd := (orderedSingletonRectCore_iff x _).mp (orderedRectInnerDst e).property
  have h := orderedRectBond_forward e.1.1
  change orderedRectBondSrc e.1.1=x at hs
  change orderedRectBondDst e.1.1=x at hd
  rw [hs,hd] at h
  exact (orderedRectForward_not_rev h) h

def orderedSingletonBranch (x y : Site (2*R+1)) : Fin 4 :=
  if y.1.val<x.1.val then 0 else if x.1.val<y.1.val then 1
  else if y.2.val<x.2.val then 2 else 3

theorem orderedSingletonBranch_neighbor_injective (x y z : Site (2*R+1))
    (hy : orderedRectForward x y ∨ orderedRectForward y x)
    (hz : orderedRectForward x z ∨ orderedRectForward z x)
    (h : orderedSingletonBranch x y=orderedSingletonBranch x z) : y=z := by
  have hdir := congrArg Fin.val h
  unfold orderedSingletonBranch at hdir
  simp only [orderedRectForward,Fin.ext_iff] at hy hz
  split_ifs at hdir <;> simp at hdir <;> apply Prod.ext <;> apply Fin.ext <;> omega

theorem orderedSingletonMixed_neighbor (x : Site (2*R+1))
    (e : OrderedRectMixedBond (orderedSingletonRectCore x)) :
    let y := (orderedRectMixedEndpoints e).2.val
    orderedRectForward x y ∨ orderedRectForward y x := by
  have ha := (orderedSingletonRectCore_iff x _).mp (orderedRectMixedEndpoints e).1.property
  rcases orderedRectMixedEndpoints_eq e with ⟨hs,hd⟩|⟨hs,hd⟩
  · have H : orderedRectForward (orderedRectMixedEndpoints e).1.val
        (orderedRectMixedEndpoints e).2.val := by
      rw [hs,hd]
      exact orderedRectBond_forward e.1
    rw [ha] at H
    exact Or.inl H
  · have H : orderedRectForward (orderedRectMixedEndpoints e).2.val
        (orderedRectMixedEndpoints e).1.val := by
      rw [hs,hd]
      exact orderedRectBond_forward e.1
    rw [ha] at H
    exact Or.inr H

theorem orderedSingletonMixed_card_le (x : Site (2*R+1)) :
    Fintype.card (OrderedRectMixedBond (orderedSingletonRectCore x))≤4 := by
  let f (e : OrderedRectMixedBond (orderedSingletonRectCore x)) :=
    orderedSingletonBranch x (orderedRectMixedEndpoints e).2.val
  have hf : Function.Injective f := by
    intro e d h
    apply orderedRectMixedEndpoints_outer_injective x.1.val x.1.val x.2.val x.2.val
    apply Subtype.ext
    exact orderedSingletonBranch_neighbor_injective x _ _
      (orderedSingletonMixed_neighbor x e) (orderedSingletonMixed_neighbor x d) h
  simpa using Fintype.card_le_of_injective f hf

def orderedSingletonWallAnchor {R : ℕ} (x : Site (2*R+1))
    (hInterior : ¬ criticalBoxBoundary R x) (wall : OrderedBoxWall) :
    orderedBoxWallLabel R wall→OrderedSingletonOutside x := by
  intro j
  refine ⟨orderedAmbientBoxWallAnchor R wall j,?_⟩
  intro hx
  have he := (orderedSingletonRectCore_iff x _).mp hx
  cases wall with
  | free => exact Empty.elim j
  | pin b =>
    change criticalExitInner R j=x at he
    exact hInterior (he ▸ criticalExitInner_on_boundary R j)

end TFIMCKG
