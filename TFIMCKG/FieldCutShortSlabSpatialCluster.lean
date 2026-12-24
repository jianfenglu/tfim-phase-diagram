module
public import TFIMCKG.FieldCutShortSlabGhostResponse
public import TFIMCKG.FieldCutPlanarBox
/-! A small good-rod cluster is strictly interior. Its integer-grid
boundary consists of genuine closed nearest-neighbor coarse bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem fieldSlabProjection_intermediate {V E : Type*} (s d : E → V) (w : E→Bool)
    (p : V→ℤ) (hstep : ∀ e, p (s e)≤p (d e)+1 ∧ p (d e)≤p (s e)+1)
    {o y : V} (h : fkIntrinsicConnected s d w o y) {i : ℤ} (ho : p o < i) (hy : i ≤ p y) :
    ∃ z, fkIntrinsicConnected s d w o z ∧ p z=i := by
  by_contra! hn
  let C x := fkIntrinsicConnected s d w o x
  let P (x : V) := C x ∧ (p x < i)
  have hEdge {x y : V} (h : ∃ e, w e=true ∧ s e=x ∧ d e=y) : P x↔P y := by
    obtain ⟨e,hw,rfl,rfl⟩ := h
    have hxy : fkIntrinsicConnected s d w (s e) (d e) := Relation.EqvGen.rel _ _ ⟨e,hw,rfl,rfl⟩
    have hLR : C (s e)→C (d e) := fun hx=>Relation.EqvGen.trans _ _ _ hx hxy
    have hRL : C (d e)→C (s e) := fun hy=>Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy)
    have hh := hstep e
    constructor
    · intro ⟨hx,hp⟩
      exact ⟨hLR hx,by have := hn (d e) (hLR hx); omega⟩
    · intro ⟨hy,hp⟩
      exact ⟨hRL hy,by have := hn (s e) (hRL hy); omega⟩
  have hTravel (x y : V) (h : fkIntrinsicConnected s d w x y) : P x ↔ P y := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel x y hh => exact hEdge hh
  exact (not_lt.mpr hy) ((hTravel o y h).mp ⟨Relation.EqvGen.refl _,ho⟩).2

theorem fieldSlabConnected_ne_rod {V E : Type*} {M m : ℕ} (s d : E→V)
    (w : GhostTrotterEdge V E V M→Bool) {o x : V} (hn : o≠x)
    (h : fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) o x) :
    fieldSlabRodGood m x w := by
  by_contra! hnR
  have hX (u v : V) (h : fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) u v) :
      u=x ↔ v=x := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel u v he =>
      obtain ⟨e,he,rfl,rfl⟩ := he
      have hh : fieldSlabCoarseGood m s d e w := of_decide_eq_true he
      exact ⟨fun h => False.elim (hnR (h ▸ hh.1.1)),fun h => False.elim (hnR (h ▸ hh.1.2))⟩
  exact hn ((hX o x h).mpr rfl)

theorem fieldSlabProjection_card {V E : Type*} [Fintype V] {M m R : ℕ} (s d : E→V)
    (w : GhostTrotterEdge V E V M→Bool)
    (p : V→ℤ) (hstep : ∀ e, p (s e)≤p (d e)+1 ∧ p (d e)≤p (s e)+1)
    {o y : V} (hy : fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) o y)
    (h₀ : p o=0) (hR : (R:ℤ)≤p y) :
    R ≤ (fieldSlabConnectedRods m s d o w).card := by
  have hex (i : Fin R) : ∃ z, fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) o z ∧
      p z=(i.val:ℤ)+1 :=
    fieldSlabProjection_intermediate s d _ p hstep hy (by omega) (by have := i.isLt; omega)
  let F : Fin R ↪ V := ⟨fun i=>(hex i).choose,by
    intro i j h
    apply Fin.ext
    have h := congrArg p h
    change p (hex i).choose=p (hex j).choose at h
    rw [(hex i).choose_spec.2,(hex j).choose_spec.2] at h
    omega⟩
  have hsub : Finset.univ.map F ⊆ fieldSlabConnectedRods m s d o w := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    have hc := (hex i).choose_spec.1
    have hne : o ≠ F i := fun h => by
      have h := congrArg p h
      change p o=p (hex i).choose at h
      rw [h₀,(hex i).choose_spec.2] at h
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fieldSlabConnected_ne_rod s d w hne hc,hc⟩
  simpa using Finset.card_le_card hsub

abbrev FieldSlabBoxEdges (R M : ℕ) :=
  GhostTrotterEdge (Site (2*R+1)) (SpinSpatialBond (2*R+1) .free) (Site (2*R+1)) M

def fieldSlabBoxConnected {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool)
    (x : Site (2*R+1)) : Prop :=
  fkIntrinsicConnected spinSpatialSrc spinSpatialDst (fieldSlabCoarseOpen m spinSpatialSrc spinSpatialDst w)
    (criticalBoxCenter R) x

def fieldSlabBoxComponent {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool) : Finset FieldGridPoint :=
  (Finset.univ.filter (fieldSlabBoxConnected m w)).map (fieldBoxChart R)

theorem fieldBoxChart_center (R : ℕ) : fieldBoxChart R (criticalBoxCenter R)=(0,0) := by
  simp [fieldBoxChart,criticalBoxCenter]

theorem fieldSlabBoxComponent_mem {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool)
    (x : Site (2*R+1)) :
    fieldBoxChart R x ∈ fieldSlabBoxComponent m w ↔ fieldSlabBoxConnected m w x := by
  simp [fieldSlabBoxComponent]

theorem fieldSlabBoxComponent_center {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool) :
    (0,0) ∈ fieldSlabBoxComponent m w := by
  rw [←fieldBoxChart_center R,fieldSlabBoxComponent_mem]
  exact Relation.EqvGen.refl _

private theorem fieldBoxBond_coord_steps {R : ℕ} (e : SpinSpatialBond (2*R+1) .free) :
    let x := fieldBoxChart R (spinSpatialSrc e)
    let y := fieldBoxChart R (spinSpatialDst e)
    x.1≤y.1+1 ∧ y.1≤x.1+1 ∧ x.2≤y.2+1 ∧ y.2≤x.2+1 := by
  intro x y
  obtain ⟨⟨u,v⟩,huv,hpair⟩ := Finset.mem_image.mp e.2
  have ha := (Finset.mem_filter.mp huv).2
  have hs := fkSpatialEdgePair_unordered e
  have hS : spinSpatialSrc e=u ∨ spinSpatialSrc e=v := by
    have hx : spinSpatialSrc e∈e.1 := by rw [hs]; exact Finset.mem_insert_self _ _
    simpa only [←hpair,Finset.mem_insert,Finset.mem_singleton] using hx
  have hD : spinSpatialDst e=u ∨ spinSpatialDst e=v := by
    have hx : spinSpatialDst e∈e.1 := by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa only [←hpair,Finset.mem_insert,Finset.mem_singleton] using hx
  simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Fin.ext_iff] at ha
  unfold x y fieldBoxChart
  rcases hS with hS|hS <;> rcases hD with hD|hD <;> rw [hS,hD] <;> dsimp <;> omega

theorem fieldSlabBoxComponent_interior {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool)
    (hsmall : (fieldSlabConnectedRods (M:=M) m spinSpatialSrc spinSpatialDst (criticalBoxCenter R) w).card<R)
    {z : FieldGridPoint} (hz : z∈fieldSlabBoxComponent m w) : fieldBoxInterior R z := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  have hY := (Finset.mem_filter.mp hy).2
  have h0 := fieldBoxChart_center R
  have hX := congrArg Prod.fst h0
  have hY₀ := congrArg Prod.snd h0
  have hBounds := fieldBoxChart_inside R y
  have cut (p : Site (2*R+1)→ℤ)
      (hs : ∀ e : SpinSpatialBond (2*R+1) .free,
        p (spinSpatialSrc e)≤p (spinSpatialDst e)+1 ∧ p (spinSpatialDst e)≤p (spinSpatialSrc e)+1)
      (h0 : p (criticalBoxCenter R)=0) (hR : (R:ℤ)≤p y) : False :=
    (Nat.not_le_of_gt hsmall) (fieldSlabProjection_card spinSpatialSrc spinSpatialDst w p hs hY h0 hR)
  unfold fieldBoxInterior fieldBoxInside at *
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hp
    exact cut (fun x=>-(fieldBoxChart R x).1)
      (fun e=> by have := fieldBoxBond_coord_steps e; dsimp at *; omega) (by simp [hX]) (by omega)
  · by_contra! hp
    exact cut (fun x=>(fieldBoxChart R x).1)
      (fun e=> (fieldBoxBond_coord_steps e).1 |> fun h=>⟨h,(fieldBoxBond_coord_steps e).2.1⟩)
      hX hp
  · by_contra! hp
    exact cut (fun x=>-(fieldBoxChart R x).2)
      (fun e=> by have := fieldBoxBond_coord_steps e; dsimp at *; omega) (by simp [hY₀]) (by omega)
  · by_contra! hp
    exact cut (fun x=>(fieldBoxChart R x).2) (fun e=> (fieldBoxBond_coord_steps e).2.2) hY₀ hp

end TFIMCKG
