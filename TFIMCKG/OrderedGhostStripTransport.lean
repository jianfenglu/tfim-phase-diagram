module
public import TFIMCKG.OrderedGhostMeshIsometry

/-! Whole-column failure does not depend on which local box is split
off from the fixed ambient Trotter graph, nor on bond orientation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V W E F H G : Type*}

def orderedMeshVertexEquiv (M : ℕ) (ev : V ≃ W) :
    GraphFKVertex V M ≃ GraphFKVertex W M :=
  Equiv.prodCongr ev (Equiv.refl _)

def orderedMeshEdgeEquiv (M : ℕ) (ev : V ≃ W) (ee : E ≃ F) :
    GraphFKEdge V E M ≃ GraphFKEdge W F M :=
  Equiv.sumCongr (Equiv.prodCongr ee (Equiv.refl _)) (Equiv.prodCongr ev (Equiv.refl _))

theorem orderedMeshIncidenceIso (M : ℕ) (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (h : orderedIncidenceIso ev ee s d s' d') :
    orderedIncidenceIso (orderedMeshVertexEquiv M ev) (orderedMeshEdgeEquiv M ev ee)
      (graphFKSrc s) (graphFKDst d) (graphFKSrc s') (graphFKDst d') := by
  rintro (⟨e,t⟩|⟨x,t⟩)
  · rcases h e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact .inl ⟨Prod.ext hs rfl, Prod.ext hd rfl⟩
    · exact .inr ⟨Prod.ext hs rfl, Prod.ext hd rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem orderedMeshColumnCross_iso (M : ℕ) (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (h : orderedIncidenceIso ev ee s d s' d')
    (m : F → Bool) (A B : W → Prop) (ω : GraphFKEdge W F M → Bool) :
    meshMaskedColumnCross s d (m ∘ ee) (A ∘ ev) (B ∘ ev) (ω ∘ orderedMeshEdgeEquiv M ev ee) ↔
      meshMaskedColumnCross s' d' m A B ω := by
  let q := orderedMeshVertexEquiv M ev
  let e := orderedMeshEdgeEquiv M ev ee
  have hh (f : GraphFKEdge V E M) :
      maskedGraphMesh (m ∘ ee) (ω ∘ e) f = maskedGraphMesh m ω (e f) := by
    cases f <;> rfl
  have hi (x y : GraphFKVertex V M) :=
    orderedConnection_iso (orderedMeshIncidenceIso M ev ee s d s' d' h)
      (maskedGraphMesh (m ∘ ee) (ω ∘ e)) (maskedGraphMesh m ω) hh x y
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact ⟨q x,q y,hx,hy,(hi x y).mp hxy⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    obtain ⟨x,rfl⟩ := q.surjective x
    obtain ⟨y,rfl⟩ := q.surjective y
    exact ⟨x,y,hx,hy,(hi x y).mpr hxy⟩

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype H] [Fintype G]

theorem ghostMeshLineConnection_iso (M : ℕ) (ev : V ≃ W) (ee : E ≃ F) (eg : H ≃ G)
    (s d : E → V) (s' d' : F → W) (l : H → V) (l' : G → W)
    (hsd : orderedIncidenceIso ev ee s d s' d')
    (hl : ∀ e, ev (l e) = l' (eg e))
    (J : E → ℝ) (J' : F → ℝ) (D : H → ℝ) (D' : G → ℝ)
    (hJ : ∀ e, J e = J' (ee e)) (hD : ∀ e, D e = D' (eg e))
    (g : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop) (P' : (GraphFKEdge W F M → Bool) → Prop)
    (hP : ∀ a, P (a ∘ orderedMeshEdgeEquiv M ev ee) ↔ P' a)
    (t : ℝ) (c : H) (i : Fin (M+1)) :
    ghostMeshLineConnection M s d l J D g P t (c,i) =
      ghostMeshLineConnection M s' d' l' J' D' g P' t (eg c,i) := by
  let q := orderedMeshVertexEquiv M ev
  let e := orderedMeshEdgeEquiv M ev ee
  let a := Equiv.sumCongr q (Equiv.refl Unit)
  let f := Equiv.prodCongr eg (Equiv.refl (Fin (M+1)))
  unfold ghostMeshLineConnection
  have hp := orderedMeshIncidenceIso M ev ee s d s' d' hsd
  have hs : orderedIncidenceIso a e
      (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
      (Sum.inl ∘ graphFKSrc s') (Sum.inl ∘ graphFKDst d') := by
    intro e
    rcases hp e with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl ⟨congrArg Sum.inl h1,congrArg Sum.inl h2⟩
    · exact .inr ⟨congrArg Sum.inl h1,congrArg Sum.inl h2⟩
  have hf : ∀ (x : H × Fin (M+1)), a (.inl (l x.1,x.2)) =
      (Sum.inl (l' (f x).1,(f x).2) : GraphFKVertex W M ⊕ Unit) := by
    intro x
    exact congrArg Sum.inl (Prod.ext (hl x.1) rfl)
  have hg : orderedIncidenceIso a f
      (fun x => .inl (l x.1,x.2)) (fun _ => .inr ())
      (fun x => .inl (l' x.1,x.2)) (fun _ => .inr ()) :=
    fun x => .inl ⟨hf x,rfl⟩
  have hj (x : GraphFKEdge V E M) : graphFKCoupling M J g x = graphFKCoupling M J' g (e x) := by
    rcases x with ⟨x,i⟩|⟨x,i⟩
    · exact congrArg (· / ((M+1:ℕ):ℝ)) (hJ x)
    · rfl
  have hb (x : H × Fin (M+1)) : ghostLineMeshDirections M D x = ghostLineMeshDirections M D' (f x) :=
    congrArg (· / ((M:ℝ)+1)) (hD x.1)
  have hh := fkGhostConditionalConnection_iso a e f _ _ _ _ _ _ P _ _ _ _ _ _ P' hs hg hj hb hP
    t (.inl (l c,i)) (.inr ())
  rw [hf (c,i)] at hh
  exact hh

theorem ghostMeshLineConnection_scale (M : ℕ) (s d : E → V) (l : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop)
    (t : ℝ) (e : H × Fin (M+1)) :
    ghostMeshLineConnection M s d l J (fun j => t * D j) g P 1 e =
      ghostMeshLineConnection M s d l J D g P t e := by
  have hK : fkAddGhostCoupling (graphFKCoupling (V := V) M J g)
        (ghostLineMeshDirections M (fun j => t * D j)) 1 =
      fkAddGhostCoupling (graphFKCoupling (V := V) M J g) (ghostLineMeshDirections M D) t := by
    funext e
    rcases e with e|⟨k,j⟩
    · rfl
    · simp [fkAddGhostCoupling,ghostLineMeshDirections,mul_div_assoc]
  unfold ghostMeshLineConnection fkGhostConditionalConnection
  rw [hK]

end TFIMCKG
