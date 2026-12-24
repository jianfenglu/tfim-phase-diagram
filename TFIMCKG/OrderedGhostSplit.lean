module
public import TFIMCKG.OrderedWiredRelabel
public import TFIMCKG.OrderedLineFieldLocalLimit
public import TFIMCKG.FKGraphIsometry
public import TFIMCKG.FKInducedDomain

/-! Physical line-field edge split. Both domains use the same permanent
ghost. Under maximal exterior support, real crossing links become the
usual boundary-field links; under closed exterior they are independent
degree-one leaves. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {V U E F C D X : Type*}

abbrev OrderedGhostInnerEdge (V E C X : Type*) (M : ℕ) :=
  GhostTrotterEdge V E C M ⊕ (X × Fin (M+1))

abbrev OrderedGhostOuterEdge (U F D : Type*) (M : ℕ) :=
  GhostTrotterEdge U F D M

def orderedGhostSpatialSplit (V U E F C D X : Type*) (M : ℕ) :
    OrderedGhostInnerEdge V E C X M ⊕ OrderedGhostOuterEdge U F D M ≃
      GhostTrotterEdge (V ⊕ U) ((E ⊕ F) ⊕ X) (C ⊕ D) M where
  toFun
  | .inl (.inl (.inl (.inl (e,t)))) => .inl (.inl (.inl (.inl e),t))
  | .inl (.inl (.inl (.inr (x,t)))) => .inl (.inr (.inl x,t))
  | .inl (.inl (.inr (c,t))) => .inr (.inl c,t)
  | .inl (.inr (e,t)) => .inl (.inl (.inr e,t))
  | .inr (.inl (.inl (e,t))) => .inl (.inl (.inl (.inr e),t))
  | .inr (.inl (.inr (x,t))) => .inl (.inr (.inr x,t))
  | .inr (.inr (c,t)) => .inr (.inr c,t)
  invFun
  | .inl (.inl (.inl (.inl e),t)) => .inl (.inl (.inl (.inl (e,t))))
  | .inl (.inl (.inl (.inr e),t)) => .inr (.inl (.inl (e,t)))
  | .inl (.inl (.inr e,t)) => .inl (.inr (e,t))
  | .inl (.inr (.inl x,t)) => .inl (.inl (.inl (.inr (x,t))))
  | .inl (.inr (.inr x,t)) => .inr (.inl (.inr (x,t)))
  | .inr (.inl c,t) => .inl (.inl (.inr (c,t)))
  | .inr (.inr c,t) => .inr (.inr (c,t))
  left_inv := by rintro ((((⟨e,t⟩|⟨x,t⟩)|⟨c,t⟩)|⟨e,t⟩)|((⟨e,t⟩|⟨x,t⟩)|⟨c,t⟩)) <;> rfl
  right_inv := by rintro ((⟨((e|e)|e),t⟩|⟨x|x,t⟩)|⟨c|c,t⟩) <;> rfl

def orderedGhostInnerVertex {M : ℕ} : GhostTrotterVertex V M → GhostTrotterVertex (V ⊕ U) M
  | .inl (x,t) => .inl (.inl x,t)
  | .inr _ => .inr ()

def orderedGhostOuterVertex {M : ℕ} : GhostTrotterVertex U M → GhostTrotterVertex (V ⊕ U) M
  | .inl (x,t) => .inl (.inr x,t)
  | .inr _ => .inr ()

def orderedGhostCollapseVertex {M : ℕ} : GhostTrotterVertex (V ⊕ U) M → GhostTrotterVertex V M
  | .inl (.inl x,t) => .inl (x,t)
  | _ => .inr ()

def orderedGhostPhysSrc (s : E → V) (o : F → U) (a : X → V) :
    ((E ⊕ F) ⊕ X) → V ⊕ U :=
  Sum.elim (Sum.elim (Sum.inl ∘ s) (Sum.inr ∘ o)) (Sum.inl ∘ a)

def orderedGhostPhysDst (d : E → V) (o : F → U) (b : X → U) :
    ((E ⊕ F) ⊕ X) → V ⊕ U :=
  Sum.elim (Sum.elim (Sum.inl ∘ d) (Sum.inr ∘ o)) (Sum.inr ∘ b)

def orderedGhostPhysField (h : C → V) (k : D → U) : C ⊕ D → V ⊕ U :=
  Sum.elim (Sum.inl ∘ h) (Sum.inr ∘ k)

/-- The same actual local edge index has crossing links reclassified
as ghost-field links once the exterior component is contracted. -/
def orderedGhostInnerReindex (V E C X : Type*) (M : ℕ) :
    OrderedGhostInnerEdge V E C X M ≃ GhostTrotterEdge V E (C ⊕ X) M where
  toFun
  | .inl (.inl e) => .inl e
  | .inl (.inr (c,t)) => .inr (.inl c,t)
  | .inr (a,t) => .inr (.inr a,t)
  invFun
  | .inl e => .inl (.inl e)
  | .inr (.inl c,t) => .inl (.inr (c,t))
  | .inr (.inr c,t) => .inr (c,t)
  left_inv := by rintro ((e|⟨c,t⟩)|⟨c,t⟩) <;> rfl
  right_inv := by rintro (e|⟨c|c,t⟩) <;> rfl

variable [Fintype V] [Fintype U] [Fintype E] [Fintype F] [Fintype C] [Fintype D] [Fintype X]

/-- Maximal exterior support induces exactly the plus-field local
ghost mean. The only wiring input is that all true exterior vertices
are connected to the permanent ghost using supported exterior edges. -/
theorem orderedGhostSplit_max_eq_plus (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U)
    (h : C → V) (k : D → U) (J : E → ℝ) (Jout : F → ℝ)
    (Ju : X → ℝ) (B : C → ℝ) (Bout : D → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ ghostTrotterStrength (V := V ⊕ U) M
      (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout) e)
    (z : V) (i : Fin (M+1)) :
    let e := orderedGhostSpatialSplit V U E F C D X M
    let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
    let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
    let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
    (∀ x : U × Fin (M+1), fkIntrinsicConnected (S ∘ e ∘ Sum.inr) (T ∘ e ∘ Sum.inr)
        (fkMaxExterior (K ∘ e)) (.inl (.inr x.1,x.2)) (.inr ())) →
    fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fkMaxExterior (K ∘ e)) =
      orderedLocalGhostMeshMean M s d (Sum.elim h a) J (Sum.elim B Ju) g z i := by
  dsimp only
  intro hWire
  let e := orderedGhostSpatialSplit V U E F C D X M
  let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
  let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
  let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
  let π : GhostTrotterVertex (V ⊕ U) M → GhostTrotterVertex V M := orderedGhostCollapseVertex
  have hsur : Function.Surjective π := fun z => ⟨orderedGhostInnerVertex (U := U) z,by cases z <;> rfl⟩
  let ss := S ∘ e ∘ Sum.inr
  let dd := T ∘ e ∘ Sum.inr
  let aa := fkMaxExterior (K ∘ e)
  have hEdge (j : OrderedGhostOuterEdge U F D M) : π (ss j) = π (dd j) := by
    rcases j with (⟨e,t⟩|⟨x,t⟩)|⟨c,t⟩ <;> rfl
  have hExact (x y : GhostTrotterVertex (V ⊕ U) M) :
      fkIntrinsicConnected ss dd aa x y ↔ π x = π y := by
    constructor
    · intro hc
      induction hc with
      | refl => rfl
      | rel x y hj =>
        obtain ⟨e,_,rfl,rfl⟩ := hj
        exact hEdge e
      | symm _ _ _ hih => exact hih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    · intro hxy
      have hG (x : GhostTrotterVertex (V ⊕ U) M) (hx : π x = .inr ()) :
          fkIntrinsicConnected ss dd aa x (.inr ()) := by
        rcases x with ⟨x|x,t⟩|⟨⟩
        · change Sum.inl (x,t) = Sum.inr () at hx
          contradiction
        · exact hWire (x,t)
        · exact Relation.EqvGen.refl _
      cases hp : π x with
      | inr u =>
        cases u
        exact Relation.EqvGen.trans _ _ _ (hG x hp)
          (Relation.EqvGen.symm _ _ (hG y (hxy.symm.trans hp)))
      | inl w =>
        have hin (x : GhostTrotterVertex (V ⊕ U) M) (hx : π x = .inl w) :
            x = orderedGhostInnerVertex (U := U) (.inl w) := by
          rcases x with ⟨x|x,t⟩|⟨⟩
          · change Sum.inl (x,t) = Sum.inl w at hx
            exact congrArg (orderedGhostInnerVertex (U := U)) hx
          · change Sum.inr () = Sum.inl w at hx
            contradiction
          · change Sum.inr () = Sum.inl w at hx
            contradiction
        rw [hin x hp,hin y (hxy.symm.trans hp)]
        exact Relation.EqvGen.refl _
  change fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fkMaxExterior (K ∘ e)) = _
  rw [fkLocalConnectionMean_eq_exterior_collapse e S T K hJ _ le_rfl π hsur hExact]
  unfold orderedLocalGhostMeshMean
  apply fkFreeConnection_iso (Equiv.refl _) (orderedGhostInnerReindex V E C X M)
  · rintro (((⟨j,t⟩|⟨x,t⟩)|⟨c,t⟩)|⟨j,t⟩) <;>
      simp [K,e,orderedGhostSpatialSplit,orderedGhostInnerReindex,ghostTrotterStrength,graphFKCoupling]
  · rintro (((⟨j,t⟩|⟨x,t⟩)|⟨c,t⟩)|⟨j,t⟩) <;> exact Or.inl ⟨rfl,rfl⟩

def orderedGhostVertexWithOuter (V U : Type*) (M : ℕ) :
    GhostTrotterVertex (V ⊕ U) M ≃ GhostTrotterVertex V M ⊕ (U × Fin (M+1)) where
  toFun
  | .inl (.inl v,t) => .inl (.inl (v,t))
  | .inl (.inr u,t) => .inr (u,t)
  | .inr _ => .inl (.inr ())
  invFun
  | .inl (.inl (v,t)) => .inl (.inl v,t)
  | .inr (u,t) => .inl (.inr u,t)
  | .inl (.inr _) => .inr ()
  left_inv := by rintro (⟨v|u,t⟩|⟨⟩) <;> rfl
  right_inv := by rintro ((⟨v,t⟩|⟨⟩)|⟨u,t⟩) <;> rfl

private theorem orderedConnection_isolated_sameEdges {A P R : Type*}
    [Fintype A] [Fintype P] [Fintype R] (s d : A → P) (J : A → ℝ) (x y : P) :
    fkConnectionProb (Sum.inl ∘ s : A → P ⊕ R) (Sum.inl ∘ d) J (.inl x) (.inl y) =
      fkConnectionProb s d J x y := by
  have hh := fkConnectionProb_isolatedExtension (U := R) (G := Empty)
      s d J Empty.elim Empty.elim x y
  rw [hh]
  symm
  apply fkFreeConnection_iso (Equiv.refl _) (Equiv.sumEmpty A Empty)
  · rintro (e|e)
    · rfl
    · exact e.elim
  · rintro (e|e)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact e.elim

/-- In a rectangle each exterior face endpoint is unique. With
exterior bonds closed this makes every crossing endpoint a distinct
free leaf, so the graph reduction gives exactly the free local mean. -/
theorem orderedGhostSplit_closed_eq_free (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U) (hb : Function.Injective b)
    (h : C → V) (k : D → U) (J : E → ℝ) (Jout : F → ℝ)
    (Ju : X → ℝ) (B : C → ℝ) (Bout : D → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ ghostTrotterStrength (V := V ⊕ U) M
      (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout) e)
    (z : V) (i : Fin (M+1)) :
    let e := orderedGhostSpatialSplit V U E F C D X M
    let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
    let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
    let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
    fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fun _ => false) =
      orderedLocalGhostMeshMean M s d h J B g z i := by
  let e := orderedGhostSpatialSplit V U E F C D X M
  let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
  let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
  let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
  let A := GhostTrotterVertex V M
  let L := X × Fin (M+1)
  let B' := U × Fin (M+1)
  let ℓ : L → B' := fun x => (b x.1,x.2)
  have hℓ : Function.Injective ℓ := by
    intro x y he
    exact Prod.ext (hb (congrArg (fun z : B' => z.1) he)) (congrArg (fun z : B' => z.2) he)
  let R := {u : B' // u ∉ Set.range ℓ}
  let _ : Fintype R := Fintype.ofFinite _
  let w : L ⊕ R ≃ B' :=
    (Equiv.sumCongr (Equiv.ofInjective ℓ hℓ) (Equiv.refl R)).trans (Equiv.Set.sumCompl (Set.range ℓ))
  have hw (x : L) : w (.inl x) = ℓ x := rfl
  have hw' (x : L) : w.symm (ℓ x) = .inl x := by
    rw [← hw,Equiv.symm_apply_apply]
  let ev : GhostTrotterVertex (V ⊕ U) M ≃ (A ⊕ L) ⊕ R :=
    ((orderedGhostVertexWithOuter V U M).trans (Equiv.sumCongr (Equiv.refl A) w.symm)).trans
      (Equiv.sumAssoc A L R).symm
  have hIn (x : A) : ev (orderedGhostInnerVertex (U := U) x) = .inl (.inl x) := by
    rcases x with ⟨x,t⟩|⟨⟩ <;> rfl
  have hOut (x : X) (t : Fin (M+1)) : ev (.inl (.inr (b x),t)) = .inl (.inr (x,t)) := by
    change (Equiv.sumAssoc A L R).symm (.inr (w.symm (ℓ (x,t)))) = _
    rw [hw']
    rfl
  let W := ghostTrotterStrength (V := V) M J g B
  let KC (u : L) : ℝ := Ju u.1 / ((M+1:ℕ):ℝ)
  let srcLeaf := fkLeafSrc (ghostTrotterSrc (n := M) s h) (fun u : L => .inl (a u.1,u.2))
  let dstLeaf := fkLeafDst (U := L) (ghostTrotterDst (H := C) (n := M) d)
  change fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fun _ => false) = _
  rw [fkLocalConnectionMean_eq_closed_exterior_graph e S T K hJ]
  calc
    _ = fkConnectionProb (Sum.inl ∘ srcLeaf : _ → (A ⊕ L) ⊕ R)
        (Sum.inl ∘ dstLeaf) (Sum.elim W KC) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (z,i)))) := by
      have hh := fkFreeConnection_iso ev (Equiv.refl (OrderedGhostInnerEdge V E C X M))
        (S ∘ e ∘ Sum.inl) (T ∘ e ∘ Sum.inl) (K ∘ e ∘ Sum.inl)
        (Sum.inl ∘ srcLeaf) (Sum.inl ∘ dstLeaf) (Sum.elim W KC)
        (by rintro (((⟨j,t⟩|⟨x,t⟩)|⟨j,t⟩)|⟨j,t⟩) <;> rfl)
        (by
          rintro (((⟨j,t⟩|⟨x,t⟩)|⟨c,t⟩)|⟨j,t⟩)
          · exact Or.inl ⟨hIn (.inl (s j,t)),hIn (.inl (d j,t))⟩
          · exact Or.inl ⟨hIn (.inl (x,t)),hIn (.inl (x,t+1))⟩
          · exact Or.inl ⟨hIn (.inl (h c,t)),hIn (.inr ())⟩
          · exact Or.inl ⟨hIn (.inl (a j,t)),hOut j t⟩)
        (.inr ()) (.inl (.inl z,i))
      exact hh
    _ = fkConnectionProb srcLeaf dstLeaf (Sum.elim W KC) (.inl (.inr ())) (.inl (.inl (z,i))) :=
      orderedConnection_isolated_sameEdges srcLeaf dstLeaf _ _ _
    _ = _ := fkLeafConnection_eq_core _ _ _ W KC _ _

/-- Exact finite good-column comparison for the physical split. The
conditional-versus-unconditional response uses the real field edges,
and is bounded by actual local plus and free ghost magnetizations. -/
theorem orderedGhostSplit_conditional_influence_le (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U) (hb : Function.Injective b)
    (h : C → V) (k : D → U) (J : E → ℝ) (Jout : F → ℝ)
    (Ju : X → ℝ) (B : C → ℝ) (Bout : D → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ ghostTrotterStrength (V := V ⊕ U) M
      (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout) e)
    (P : (GraphFKEdge (V ⊕ U) ((E ⊕ F) ⊕ X) M → Bool) → Prop)
    (hP : P (fun _ => false)) (Pout : (OrderedGhostOuterEdge U F D M → Bool) → Prop)
    (z : V) (i : Fin (M+1)) :
    let e := orderedGhostSpatialSplit V U E F C D X M
    let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
    let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
    let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
    let A := Sum.inl ∘ graphFKSrc (M := M) (orderedGhostPhysSrc s p a)
    let A' := Sum.inl ∘ graphFKDst (M := M) (orderedGhostPhysDst d q b)
    let U' := fun e : (C ⊕ D) × Fin (M+1) => .inl (orderedGhostPhysField h k e.1,e.2)
    let V' := fun _ : (C ⊕ D) × Fin (M+1) => (Sum.inr () : GhostTrotterVertex (V ⊕ U) M)
    let K₀ := graphFKCoupling (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g
    let K₁ := ghostLineMeshDirections M (Sum.elim B Bout)
    let conn := fun Q => fkGhostConditionalConnection A A' U' V' K₀ K₁ Q 1 (.inr ()) (.inl (.inl z,i))
    (∀ w : GhostTrotterEdge (V ⊕ U) ((E ⊕ F) ⊕ X) (C ⊕ D) M → Bool,
      P (w ∘ Sum.inl) ↔ Pout (w ∘ e ∘ Sum.inr)) →
    (∀ x : U × Fin (M+1), fkIntrinsicConnected (S ∘ e ∘ Sum.inr) (T ∘ e ∘ Sum.inr)
        (fkMaxExterior (K ∘ e)) (.inl (.inr x.1,x.2)) (.inr ())) →
    |conn P - conn (fun _ => True)| ≤
      orderedLocalGhostMeshMean M s d (Sum.elim h a) J (Sum.elim B Ju) g z i -
      orderedLocalGhostMeshMean M s d h J B g z i := by
  dsimp only
  intro hExt hWire
  let e := orderedGhostSpatialSplit V U E F C D X M
  let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
  let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
  let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
  let A : GraphFKEdge (V ⊕ U) ((E ⊕ F) ⊕ X) M → GhostTrotterVertex (V ⊕ U) M :=
    Sum.inl ∘ graphFKSrc (M := M) (orderedGhostPhysSrc s p a)
  let A' : GraphFKEdge (V ⊕ U) ((E ⊕ F) ⊕ X) M → GhostTrotterVertex (V ⊕ U) M :=
    Sum.inl ∘ graphFKDst (M := M) (orderedGhostPhysDst d q b)
  let U' := fun e : (C ⊕ D) × Fin (M+1) => (Sum.inl (orderedGhostPhysField h k e.1,e.2)
    : GhostTrotterVertex (V ⊕ U) M)
  let V' := fun _ : (C ⊕ D) × Fin (M+1) => (Sum.inr () : GhostTrotterVertex (V ⊕ U) M)
  let K₀ := graphFKCoupling (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g
  let K₁ := ghostLineMeshDirections M (Sum.elim B Bout)
  have hS : Sum.elim A U' = S := by funext i; cases i <;> rfl
  have hT : Sum.elim A' V' = T := by funext i; cases i <;> rfl
  have hK : fkAddGhostCoupling K₀ K₁ 1 = K := by
    funext i
    rcases i with i|⟨j,t⟩
    · rfl
    · simp [K₀,K₁,K,fkAddGhostCoupling,ghostLineMeshDirections,ghostTrotterStrength]
  have hJ' : ∀ e, 0 ≤ fkAddGhostCoupling K₀ K₁ 1 e := by rw [hK]; exact hJ
  have H := fkGhostConnection_influence_le_boundary A A' U' V' K₀ K₁ 1 P hJ' hP e Pout hExt
    (.inr ()) (.inl (.inl z,i))
  dsimp only at H
  rw [hS,hT,hK] at H
  have hp := orderedGhostSplit_max_eq_plus M s d p q a b h k J Jout Ju B Bout g hJ z i
  dsimp only at hp
  have hf := orderedGhostSplit_closed_eq_free M s d p q a b hb h k J Jout Ju B Bout g hJ z i
  dsimp only at hf
  change _ ≤ orderedLocalGhostMeshMean M s d (Sum.elim h a) J (Sum.elim B Ju) g z i -
    orderedLocalGhostMeshMean M s d h J B g z i
  change _ ≤ fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fkMaxExterior (K ∘ e)) -
    fkLocalConnectionMean e S T K (.inr ()) (.inl (.inl z,i)) (fun _ => false) at H
  rw [hp hWire,hf] at H
  exact H

end TFIMCKG
