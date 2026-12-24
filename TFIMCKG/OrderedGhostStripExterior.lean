module
public import TFIMCKG.OrderedGhostSplit

/-! The intrinsic strip event is measurable from exterior physical
links whenever the tested local square is separated from the strip.
Ignored ghost links are never used to decide the event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {V E : Type*}

theorem meshMaskedColumnCross_eq_of_active_edges (M : ℕ) (src dst : E → V)
    (H : E → Bool) (A B C : V → Prop) (hA : ∀ x, A x → C x)
    (hH : ∀ e, H e = true → C (src e) ∧ C (dst e))
    (a b : GraphFKEdge V E M → Bool)
    (hSpace : ∀ e t, H e = true → a (.inl (e,t)) = b (.inl (e,t)))
    (hTime : ∀ x t, C x → a (.inr (x,t)) = b (.inr (x,t))) :
    meshMaskedColumnCross src dst H A B a ↔ meshMaskedColumnCross src dst H A B b := by
  let s := graphFKSrc (M := M) src
  let d := graphFKDst (M := M) dst
  let P := fun z : GraphFKVertex V M => C z.1
  have hTransfer (u v : GraphFKEdge V E M → Bool)
      (hs : ∀ e t, H e = true → u (.inl (e,t)) = v (.inl (e,t)))
      (ht : ∀ x t, C x → u (.inr (x,t)) = v (.inr (x,t)))
      {x y : GraphFKVertex V M} (hc : fkIntrinsicConnected s d (maskedGraphMesh H u) x y) :
      (P x ↔ P y) ∧ (P x → fkIntrinsicConnected s d (maskedGraphMesh H v) x y) := by
    induction hc with
    | refl x => exact ⟨Iff.rfl,fun _ => Relation.EqvGen.refl _⟩
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      rcases e with ⟨j,t⟩|⟨j,t⟩
      · have hHJ : H j = true := (Bool.and_eq_true_iff.mp he).1
        obtain ⟨hS,hD⟩ := hH j hHJ
        refine ⟨iff_of_true hS hD,fun _ => Relation.EqvGen.rel _ _ ⟨.inl (j,t),?_,rfl,rfl⟩⟩
        have hh : maskedGraphMesh H u (.inl (j,t)) = maskedGraphMesh H v (.inl (j,t)) := by
          simp only [maskedGraphMesh,hs j t hHJ]
        exact hh.symm.trans he
      · refine ⟨Iff.rfl,fun hP => Relation.EqvGen.rel _ _ ⟨.inr (j,t),?_,rfl,rfl⟩⟩
        exact (ht j t hP).symm.trans he
    | symm x y _ ih =>
      exact ⟨ih.1.symm,fun hP => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hP))⟩
    | trans x y z _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1,fun hx => Relation.EqvGen.trans _ _ _ (ih₁.2 hx) (ih₂.2 (ih₁.1.mp hx))⟩
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact ⟨x,y,hx,hy,(hTransfer a b hSpace hTime hxy).2 (hA _ hx)⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact ⟨x,y,hx,hy,(hTransfer b a (fun j t hh => (hSpace j t hh).symm)
      (fun j t hh => (hTime j t hh).symm) hxy).2 (hA _ hx)⟩

variable {I O G : Type*}

def orderedOutsidePhysicalMeshBits (M : ℕ) (e : I ⊕ O ≃ GraphFKEdge V E M ⊕ G)
    (w : O → Bool) (a : GraphFKEdge V E M) : Bool :=
  match e.symm (.inl a) with
  | .inl _ => false
  | .inr o => w o

/-- Exterior measurability of the exact whole-column strip event used
by the finite ghost derivative. The premises are only which edge
indices can be used by a path inside the strip. -/
theorem orderedGhostStrip_failure_exterior (M : ℕ)
    (e : I ⊕ O ≃ GraphFKEdge V E M ⊕ G)
    (src dst : E → V) (H : E → Bool) (A B C : V → Prop)
    (hA : ∀ x, A x → C x)
    (hH : ∀ j, H j = true → C (src j) ∧ C (dst j))
    (hSpace : ∀ j t, H j = true → ∃ o, e (.inr o) = .inl (.inl (j,t)))
    (hTime : ∀ x t, C x → ∃ o, e (.inr o) = .inl (.inr (x,t))) :
    ∃ Pout : (O → Bool) → Prop, ∀ w : GraphFKEdge V E M ⊕ G → Bool,
      (¬meshMaskedColumnCross src dst H A B (w ∘ Sum.inl)) ↔ Pout (w ∘ e ∘ Sum.inr) := by
  refine ⟨fun w => ¬meshMaskedColumnCross src dst H A B (orderedOutsidePhysicalMeshBits M e w),?_⟩
  intro w
  apply Iff.not
  apply meshMaskedColumnCross_eq_of_active_edges M src dst H A B C hA hH
  · intro j t hj
    obtain ⟨o,ho⟩ := hSpace j t hj
    unfold orderedOutsidePhysicalMeshBits
    rw [← ho,Equiv.symm_apply_apply]
    simp [Function.comp_def,ho]
  · intro x t hx
    obtain ⟨o,ho⟩ := hTime x t hx
    unfold orderedOutsidePhysicalMeshBits
    rw [← ho,Equiv.symm_apply_apply]
    simp [Function.comp_def,ho]

section SpatialWiring
variable {U F C D X : Type*}

/-- Spatial positive-bond paths in the complement lift at the very
same Trotter time to supported exterior paths. A single exterior line
field link at each slice then wires all exterior vertices to the
permanent ghost. -/
theorem orderedGhostSplit_wired_of_spatialPaths (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U)
    (h : C → V) (k : D → U) (J : E → ℝ) (Jout : F → ℝ)
    (Ju : X → ℝ) (B : C → ℝ) (Bout : D → ℝ) (g : ℝ)
    (j₀ : D) (hj : 0 < Bout j₀)
    (hpaths : ∀ x, fkIntrinsicConnected p q (fun j => decide (0 < Jout j)) x (k j₀)) :
    let e := orderedGhostSpatialSplit V U E F C D X M
    let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
    let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
    let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
    ∀ x : U × Fin (M+1), fkIntrinsicConnected (S ∘ e ∘ Sum.inr) (T ∘ e ∘ Sum.inr)
        (fkMaxExterior (K ∘ e)) (.inl (.inr x.1,x.2)) (.inr ()) := by
  dsimp only
  let e := orderedGhostSpatialSplit V U E F C D X M
  let S := ghostTrotterSrc (n := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysField h k)
  let T := ghostTrotterDst (H := C ⊕ D) (n := M) (orderedGhostPhysDst d q b)
  let K := ghostTrotterStrength (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim B Bout)
  let ee := fkMaxExterior (K ∘ e)
  let ss := S ∘ e ∘ Sum.inr
  let dd := T ∘ e ∘ Sum.inr
  intro x
  obtain ⟨x,i⟩ := x
  let l (x : U) : GhostTrotterVertex (V ⊕ U) M := .inl (.inr x,i)
  have hlift {x y : U} (hconn : fkIntrinsicConnected p q (fun j => decide (0 < Jout j)) x y) :
      fkIntrinsicConnected ss dd ee (l x) (l y) := by
    induction hconn with
    | refl => exact Relation.EqvGen.refl _
    | rel u v hrel =>
      obtain ⟨f,hf,rfl,rfl⟩ := hrel
      have h0 : 0 < Jout f := of_decide_eq_true hf
      have he : ee (.inl (.inl (f,i))) = true := by
        apply decide_eq_true
        change 0 < Jout f / ((M+1:ℕ):ℝ)
        exact div_pos h0 (by positivity)
      exact Relation.EqvGen.rel _ _ ⟨.inl (.inl (f,i)),he,rfl,rfl⟩
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hlast : ee (.inr (j₀,i)) = true := by
    apply decide_eq_true
    change 0 < Bout j₀ / ((M:ℝ)+1)
    exact div_pos hj (by positivity)
  exact Relation.EqvGen.trans _ _ _ (hlift (hpaths x))
    (Relation.EqvGen.rel _ _ ⟨.inr (j₀,i),hlast,rfl,rfl⟩)

end SpatialWiring
section ActualSplit
variable {U F C D X : Type*}
variable [Fintype V] [Fintype U] [Fintype E] [Fintype F] [Fintype C] [Fintype D] [Fintype X]

omit [Fintype V] [Fintype U] [Fintype E] [Fintype F] [Fintype C] [Fintype D] [Fintype X] in
/-- For the physical split, spatial separation of the core and strip
alone makes every active physical strip edge exterior. -/
theorem orderedGhostSplit_strip_exterior (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U)
    (H : ((E ⊕ F) ⊕ X) → Bool) (A B S : V ⊕ U → Prop)
    (hA : ∀ z, A z → S z)
    (hH : ∀ e, H e = true → S (orderedGhostPhysSrc s p a e) ∧ S (orderedGhostPhysDst d q b e))
    (hsep : ∀ x : V, ¬S (.inl x)) :
    let e := orderedGhostSpatialSplit V U E F C D X M
    ∃ Pout : (OrderedGhostOuterEdge U F D M → Bool) → Prop,
      ∀ w : GhostTrotterEdge (V ⊕ U) ((E ⊕ F) ⊕ X) (C ⊕ D) M → Bool,
      (¬meshMaskedColumnCross (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b) H A B
        (w ∘ Sum.inl)) ↔ Pout (w ∘ e ∘ Sum.inr) := by
  dsimp only
  apply orderedGhostStrip_failure_exterior M (orderedGhostSpatialSplit V U E F C D X M)
    (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b) H A B S hA hH
  · rintro ((j|j)|j) t hj
    · exact False.elim (hsep _ (hH _ hj).1)
    · exact ⟨.inl (.inl (j,t)),rfl⟩
    · exact False.elim (hsep _ (hH _ hj).1)
  · rintro (x|x) t hx
    · exact False.elim (hsep x hx)
    · exact ⟨.inl (.inr (x,t)),rfl⟩

/-- Fully specialized finite local strip comparison. After supplying
the spatial support of the masked strip, the unique external face
endpoints, and physical spatial paths to an exterior positive field
site, the bound is the actual local plus-free response. Neither
exterior observability nor wiring of the Trotter law is assumed. -/
theorem orderedGhostSplit_masked_strip_influence_le (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U) (hb : Function.Injective b)
    (h : C → V) (k : D → U) (J : E → ℝ) (Jout : F → ℝ)
    (Ju : X → ℝ) (Bline : C → ℝ) (Bout : D → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ ghostTrotterStrength (V := V ⊕ U) M
      (Sum.elim (Sum.elim J Jout) Ju) g (Sum.elim Bline Bout) e)
    (mask : ((E ⊕ F) ⊕ X) → Bool) (A B S : V ⊕ U → Prop)
    (hAB : ∀ x, A x → ¬B x) (hA : ∀ z, A z → S z)
    (hH : ∀ e, mask e = true → S (orderedGhostPhysSrc s p a e) ∧ S (orderedGhostPhysDst d q b e))
    (hsep : ∀ x : V, ¬S (.inl x))
    (j₀ : D) (hj : 0 < Bout j₀)
    (hpaths : ∀ x, fkIntrinsicConnected p q (fun j => decide (0 < Jout j)) x (k j₀))
    (z : V) (i : Fin (M+1)) :
    let A₀ := Sum.inl ∘ graphFKSrc (M := M) (orderedGhostPhysSrc s p a)
    let A' := Sum.inl ∘ graphFKDst (M := M) (orderedGhostPhysDst d q b)
    let U' := fun e : (C ⊕ D) × Fin (M+1) => .inl (orderedGhostPhysField h k e.1,e.2)
    let V' := fun _ : (C ⊕ D) × Fin (M+1) => (Sum.inr () : GhostTrotterVertex (V ⊕ U) M)
    let K₀ := graphFKCoupling (V := V ⊕ U) M (Sum.elim (Sum.elim J Jout) Ju) g
    let K₁ := ghostLineMeshDirections M (Sum.elim Bline Bout)
    let conn := fun Q => fkGhostConditionalConnection A₀ A' U' V' K₀ K₁ Q 1 (.inr ()) (.inl (.inl z,i))
    |conn (fun w => ¬meshMaskedColumnCross (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b) mask A B w) -
      conn (fun _ => True)| ≤
      orderedLocalGhostMeshMean M s d (Sum.elim h a) J (Sum.elim Bline Ju) g z i -
      orderedLocalGhostMeshMean M s d h J Bline g z i := by
  let P := fun w => ¬meshMaskedColumnCross (M := M) (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b)
    mask A B w
  have hP : P (fun _ => false) := ghostMeshMaskedColumnCross_not_allClosed _ _ mask A B hAB
  obtain ⟨Pout,hExt⟩ := orderedGhostSplit_strip_exterior (C := C) (D := D) M s d p q a b
    mask A B S hA hH hsep
  have hWire := orderedGhostSplit_wired_of_spatialPaths M s d p q a b h k J Jout Ju Bline Bout g j₀ hj hpaths
  exact orderedGhostSplit_conditional_influence_le M s d p q a b hb h k J Jout Ju Bline Bout g
    hJ P hP Pout z i hExt hWire

end ActualSplit
end TFIMCKG
