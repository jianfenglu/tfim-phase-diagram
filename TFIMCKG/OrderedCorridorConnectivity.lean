module
public import TFIMCKG.OrderedPoissonStripLimit

/-! Literal corridor connectivity on the periodic Trotter circle.
The bottom endpoint is the actual physical time-zero vertex, not a
contracted time-labelled proxy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*}

def orderedMeshClearColumn {M : ℕ} (ω : GraphFKEdge V E M → Bool) (x : V) : Prop :=
  ∀ t, ω (.inr (x,t)) = true

def orderedMeshBridgeIn {M : ℕ} (ω : GraphFKEdge V E M → Bool)
    (e : E) (A : Set (Fin (M+1))) : Prop :=
  ∃ t ∈ A, ω (.inl (e,t)) = true

theorem orderedMeshClearColumn_seam {M : ℕ} (s d : E → V) (ω : GraphFKEdge V E M → Bool)
    (x : V) (hx : orderedMeshClearColumn ω x) (t : Fin (M+1)) :
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (x,0) (x,t) := by
  have hz (j : ℕ) (hj : j ≤ t.val) :
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (x,0)
        (x,(⟨j,hj.trans_lt t.isLt⟩ : Fin (M+1))) := by
    induction j with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      have h0 : j ≤ t.val := by omega
      let i : Fin (M+1) := ⟨j,h0.trans_lt t.isLt⟩
      have hi : i+1 = (⟨j+1,hj.trans_lt t.isLt⟩ : Fin (M+1)) := by
        apply Fin.ext
        have hb : j+1 < M+1 := hj.trans_lt t.isLt
        simp [i,Fin.add_def,Nat.mod_eq_of_lt hb]
      apply Relation.EqvGen.trans _ (x,i) _ (ih h0)
      exact Relation.EqvGen.rel _ _ ⟨.inr (x,i),hx i,rfl,Prod.ext rfl hi⟩
  have he : (⟨t.val,t.isLt⟩ : Fin (M+1)) = t := Fin.ext rfl
  simpa only [he] using hz t.val le_rfl

theorem orderedMeshClearColumn_times {M : ℕ} (s d : E → V) (ω : GraphFKEdge V E M → Bool)
    (x : V) (hx : orderedMeshClearColumn ω x) (t u : Fin (M+1)) :
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (x,t) (x,u) :=
  Relation.EqvGen.trans _ (x,0) _
    (Relation.EqvGen.symm _ _ (orderedMeshClearColumn_seam s d ω x hx t))
    (orderedMeshClearColumn_seam s d ω x hx u)

theorem orderedMeshBridge_connect {M : ℕ} (s d : E → V) (ω : GraphFKEdge V E M → Bool)
    (e : E) (x y : V)
    (he : (s e = x ∧ d e = y) ∨ (s e = y ∧ d e = x)) (t : Fin (M+1))
    (hopen : ω (.inl (e,t)) = true) :
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (x,t) (y,t) := by
  rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Relation.EqvGen.rel _ _ ⟨.inl (e,t),hopen,Prod.ext h1 rfl,Prod.ext h2 rfl⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨.inl (e,t),hopen,Prod.ext h1 rfl,Prod.ext h2 rfl⟩)

/-- A stack of clear physical columns and their successive actual
bridges is enough to connect either endpoint time; the entry contact
is deliberately treated separately to allow deaths in that column. -/
theorem orderedMeshClearCorridor {M k : ℕ} (s d : E → V) (ω : GraphFKEdge V E M → Bool)
    (site : ℕ → V) (edge : ℕ → E)
    (hclear : ∀ j ≤ k, orderedMeshClearColumn ω (site j))
    (hEdge : ∀ j < k,
      (s (edge j) = site j ∧ d (edge j) = site (j+1)) ∨
      (s (edge j) = site (j+1) ∧ d (edge j) = site j))
    (hopen : ∀ j < k, ∃ t, ω (.inl (edge j,t)) = true) (u v : Fin (M+1)) :
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (site 0,u) (site k,v) := by
  have h (j : ℕ) (hj : j ≤ k) :
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (site 0,u) (site j,0) := by
    induction j with
    | zero => exact orderedMeshClearColumn_times s d ω _ (hclear _ hj) _ _
    | succ j ih =>
      have hlt : j < k := by omega
      obtain ⟨t,ht⟩ := hopen j hlt
      apply Relation.EqvGen.trans _ (site j,0) _ (ih hlt.le)
      apply Relation.EqvGen.trans _ (site j,t) _
        (orderedMeshClearColumn_times s d ω _ (hclear _ hlt.le) _ _)
      apply Relation.EqvGen.trans _ (site (j+1),t) _
        (orderedMeshBridge_connect s d ω (edge j) _ _ (hEdge j hlt) t ht)
      exact orderedMeshClearColumn_times s d ω _ (hclear _ hj) _ _
  exact Relation.EqvGen.trans _ (site k,0) _ (h k le_rfl)
    (orderedMeshClearColumn_seam s d ω _ (hclear _ le_rfl) v)

/-- Exposed-face gluing: if the entry spatial bond has a bridge in the
specified physical contact times, the complete corridor joins the
bottom time-zero spin to the original exposed cluster. -/
theorem orderedMeshExposedCorridor_seam {M k : ℕ} (s d : E → V) (ω : GraphFKEdge V E M → Bool)
    (site : ℕ → V) (edge : ℕ → E)
    (hclear : ∀ j ≤ k, orderedMeshClearColumn ω (site j))
    (hEdge : ∀ j < k,
      (s (edge j) = site j ∧ d (edge j) = site (j+1)) ∨
      (s (edge j) = site (j+1) ∧ d (edge j) = site j))
    (hopen : ∀ j < k, ∃ t, ω (.inl (edge j,t)) = true)
    (entry : E) (x : V) (C : Set (Fin (M+1))) (y : GraphFKVertex V M)
    (hEntry : (s entry = site k ∧ d entry = x) ∨ (s entry = x ∧ d entry = site k))
    (hContact : ∀ t ∈ C, fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (x,t) y)
    (hNew : orderedMeshBridgeIn ω entry C) :
    orderedMeshClearColumn ω (site 0) ∧
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) ω (site 0,0) y := by
  obtain ⟨t,ht,hop⟩ := hNew
  refine ⟨hclear 0 (Nat.zero_le _),?_⟩
  apply Relation.EqvGen.trans _ (site k,t) _
    (orderedMeshClearCorridor s d ω site edge hclear hEdge hopen 0 t)
  exact Relation.EqvGen.trans _ (x,t) _
    (orderedMeshBridge_connect s d ω entry _ _ hEntry t hop) (hContact t ht)

end TFIMCKG
