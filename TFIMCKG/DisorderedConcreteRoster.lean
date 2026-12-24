module
public import TFIMCKG.DisorderedRosterForest
/-! A concrete complete b-ary schedule with material slots at all
depths (including the last leaf generation) and one coin at each
internal node. The scheduler is not allowed to depend on the coins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev DisorderedMaterialAddress (b n k : ℕ) :=
  Fin k × (Σ j : Fin (n+1), Fin j.val→Fin b)

def disorderedDecodeAddress (b : ℕ) : (n : ℕ)→DisorderedGWAddress b n→Σ j : Fin n,Fin j.val→Fin b
  | 0,a => nomatch a
  | _+1,.inl _ => ⟨0,Fin.elim0⟩
  | n+1,.inr (i,u) =>
    let p := disorderedDecodeAddress b n u
    ⟨p.1.succ,Fin.cons (α:=fun _=>Fin b) i p.2⟩

theorem disorderedDecodeAddress_roundtrip (b n : ℕ) (u : DisorderedGWAddress b n) :
    disorderedGWAddressOf b n (disorderedDecodeAddress b n u).1.val
      (disorderedDecodeAddress b n u).1.isLt (disorderedDecodeAddress b n u).2=u := by
  induction n with
  | zero => exact Empty.elim u
  | succ n ih =>
    rcases u with (h|⟨i,v⟩)
    · cases h; rfl
    · change Sum.inr (i,disorderedGWAddressOf b n (disorderedDecodeAddress b n v).1.val
        (disorderedDecodeAddress b n v).1.isLt (disorderedDecodeAddress b n v).2)=Sum.inr (i,v)
      rw [ih v]

theorem disorderedDecodeAddress_depth (b n : ℕ) (u : DisorderedGWAddress b n) :
    (disorderedDecodeAddress b n u).1.val=disorderedGWAddressDepth b n u := by
  rw [← disorderedGWAddressOf_depth b n (disorderedDecodeAddress b n u).1.val
    (disorderedDecodeAddress b n u).1.isLt (disorderedDecodeAddress b n u).2,
    disorderedDecodeAddress_roundtrip]

def disorderedMaterialOfInternal {b n k : ℕ} (u : DisorderedForestAddress b n k) :
    DisorderedMaterialAddress b n k :=
  let p := disorderedDecodeAddress b n u.2
  (u.1,⟨p.1.castSucc,p.2⟩)

def disorderedMaterialChild {b n k : ℕ} (u : DisorderedForestAddress b n k) :
    Fin b↪DisorderedMaterialAddress b n k where
  toFun i :=
    let p := disorderedDecodeAddress b n u.2
    (u.1,⟨p.1.succ,Fin.snoc (α:=fun _=>Fin b) p.2 i⟩)
  inj' := by
    intro i j h
    have h' := congrArg Prod.snd h
    have he : Fin.snoc (α:=fun _=>Fin b) (disorderedDecodeAddress b n u.2).2 i =
        Fin.snoc (α:=fun _=>Fin b) (disorderedDecodeAddress b n u.2).2 j := by
      simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using h'
    simpa only [Fin.snoc_last] using congrFun he (Fin.last _)

def disorderedMaterialSlotLive {b n k : ℕ} (w : DisorderedGWCoinsForest b n k)
    (a : DisorderedMaterialAddress b n k) : Prop :=
  disorderedGWLive b n a.2.1.val (disorderedGWCoinsTree b n (w a.1)) a.2.2=true

theorem disorderedMaterial_internal_live {b n k : ℕ} (w : DisorderedGWCoinsForest b n k)
    (u : DisorderedForestAddress b n k) :
    disorderedMaterialSlotLive w (disorderedMaterialOfInternal u) ↔
      disorderedGWAddressLive b n (disorderedGWCoinsTree b n (w u.1)) u.2=true := by
  unfold disorderedMaterialSlotLive disorderedMaterialOfInternal
  let q := disorderedDecodeAddress b n u.2
  have h := disorderedGW_liveAddress_eq b n q.1.val q.1.isLt
    (disorderedGWCoinsTree b n (w u.1)) q.2
  rw [disorderedDecodeAddress_roundtrip] at h
  exact ⟨fun h' => h.trans h',fun h' => h.symm.trans h'⟩

theorem disorderedMaterial_child_live {b n k : ℕ} (w : DisorderedGWCoinsForest b n k)
    (u : DisorderedForestAddress b n k) (j : Fin b)
    (hL : disorderedMaterialSlotLive w (disorderedMaterialOfInternal u))
    (hCoin : disorderedGWCoinsForestFlat b n k w u=true) :
    disorderedMaterialSlotLive w (disorderedMaterialChild u j) := by
  let q := disorderedDecodeAddress b n u.2
  have hEq : disorderedGWAddressOf b n q.1.val q.1.isLt q.2=u.2 :=
    disorderedDecodeAddress_roundtrip b n u.2
  have hCoin' : disorderedGWCoinsFlat b n (w u.1)
      (disorderedGWAddressOf b n q.1.val q.1.isLt q.2)=true := by
    rw [hEq]
    exact hCoin
  exact disorderedGW_child_live b n q.1.val q.1.isLt (w u.1) q.2 j hL hCoin'

def disorderedActualSchedule (b n k : ℕ)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (j : ℕ) : Option (DisorderedMaterialAddress b n k × (Fin b↪DisorderedMaterialAddress b n k)) :=
  if h : j<Fintype.card (DisorderedForestAddress b n k) then
    let u := e ⟨j,h⟩
    some (disorderedMaterialOfInternal u,disorderedMaterialChild u)
  else none

theorem disorderedActualSchedule_at (b n k : ℕ)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (i : Fin (Fintype.card (DisorderedForestAddress b n k))) :
    disorderedActualSchedule b n k e i.val =
      some (disorderedMaterialOfInternal (e i),disorderedMaterialChild (e i)) := by
  unfold disorderedActualSchedule
  rw [dite_eq_left i.isLt]

section
variable {V X : Type*} [DecidableEq V]

theorem disorderedConcreteRoster_forest_average
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) (b n k : ℕ) (hD : ∀ x,(D x).card≤b)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (stop : ℕ→DisorderedRosterState (DisorderedMaterialAddress b n k) V X→Bool)
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hRoot : ∀ a x,s.labels a=some x→a.2.1.val=0) :
    let schedule := disorderedActualSchedule b n k e
    let step := disorderedRosterScanner Λ D p hLocal hD schedule
    let path (w : DisorderedGWCoinsForest b n k) :=
      disorderedExecuteStop step stop (Fintype.card (DisorderedForestAddress b n k)) 0 s
        (disorderedGWForestScheduledTape b n k e w)
    ∃ F : DisorderedGWForest b n k→ℂ,
      (∀ w,F (disorderedGWCoinsForestTree b n k w)=Λ (path w).2.test) ∧
      Λ s.test=∑ u,(disorderedGWForestWeight b n k p u:ℂ)*F u := by
  intro schedule step path
  apply disorderedRosterStopped_forest_average Λ D p hLocal b n k hD e schedule stop 0 s
    disorderedMaterialSlotLive
  · intro w a x hx
    rcases a with ⟨i,j,q⟩
    have hj : j.val=0 := hRoot _ _ hx
    have hj' : j=0 := Fin.ext hj
    subst j
    cases n <;> rfl
  · intro w i a child hsc hl
    simp only [zero_add,schedule,disorderedActualSchedule_at] at hsc
    have hE := Option.some.inj hsc
    have ha : disorderedMaterialOfInternal (e i)=a := congrArg Prod.fst hE
    subst a
    exact (disorderedMaterial_internal_live w (e i)).1 hl
  · intro w i a child hsc hl hcoin j
    simp only [zero_add,schedule,disorderedActualSchedule_at] at hsc
    have hE := Option.some.inj hsc
    have ha : disorderedMaterialOfInternal (e i)=a := congrArg Prod.fst hE
    have hc : disorderedMaterialChild (e i)=child := congrArg Prod.snd hE
    subst a child
    exact disorderedMaterial_child_live w (e i) j hl hcoin
end
end TFIMCKG
