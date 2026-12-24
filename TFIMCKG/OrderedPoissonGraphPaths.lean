module

public import TFIMCKG.OrderedPoissonGridMarks
public import TFIMCKG.OrderedFKPoissonCompare
public import TFIMCKG.OrderedCommonPoissonLimit

/-! Actual graph projections of a common bounded-time Poisson sample.
The physical mark types are spatial/ghost bridges and temporal deaths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

variable {V E : Type*} [Fintype V] [Fintype E]
variable [MeasurableSpace (E ⊕ V)]

def graphPoissonSampleOpen {n : ℕ} (z : Fin n → (E ⊕ V) × ℝ) (M : ℕ) :
    GraphFKEdge V E M → Bool :=
  markedOpen (fun e : E × Fin (M+1) => circleSampleGridBits z M (.inl e.1,e.2))
    (fun e : V × Fin (M+1) => circleSampleGridBits z M (.inr e.1,e.2))

def graphPoissonMarkedOpen {n L : ℕ} (z : Fin n → (E ⊕ V) × ℝ) (t : Fin (L+1) → ℝ) :
    MarkedEdge V E (Fin (L+1)) → Bool :=
  markedOpen (fun e : E × Fin (L+1) => circleSampleMarkedBits z t (.inl e.1,e.2))
    (fun e : V × Fin (L+1) => circleSampleMarkedBits z t (.inr e.1,e.2))

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem graphFKSrc_eq_marked (M : ℕ) (src : E → V) :
    graphFKSrc (M := M) src = markedSrc (P := Fin (M+1)) src := by
  funext e
  rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem graphFKDst_eq_marked (M : ℕ) (dst : E → V) :
    graphFKDst (M := M) dst = markedDst dst (fun i : Fin (M+1) => i+1) := by
  funext e
  rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem graphPoissonSample_eq_projected {n L M : ℕ} (z : Fin n → (E ⊕ V) × ℝ)
    (t : Fin (L+1) → ℝ) (m : Fin (L+1) → Fin (M+1))
    (h : circleSampleGridBits z M = meshMarkedBits m (circleSampleMarkedBits z t)) :
    graphPoissonSampleOpen z M =
      markedOpen (meshMarkedBits m (fun e : E × Fin (L+1) =>
        circleSampleMarkedBits z t (.inl e.1,e.2)))
        (meshMarkedBits m (fun e : V × Fin (L+1) =>
        circleSampleMarkedBits z t (.inr e.1,e.2))) := by
  unfold graphPoissonSampleOpen
  rw [h]
  rfl

/-- For almost every genuine common Poisson sample, the mesh cluster
count eventually equals the continuum marked graph cluster count. A
finite set of arbitrary measured times may be included in the phases. -/
theorem graphPoissonSample_clusters_eventually_stable (src dst : E → V)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p,
      ∃ L : ℕ, ∃ t : Fin L → ℝ, StrictMono t ∧
        (∀ q ∈ Q, q ∈ Set.range t) ∧
        ∀ᶠ M : ℕ in atTop,
          graphMeshClusters M src dst (graphPoissonSampleOpen w.2 M) =
          Nat.card (Quotient (fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
            (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) t 1)))) := by
  filter_upwards [markedPoissonCircle_ae_gridRep r p hp Q hQ] with w ⟨L,t,hmono,_,hq,_,ht⟩
  refine ⟨L,t,hmono,hq,?_⟩
  let t' := Fin.snoc (α := fun _ => ℝ) t 1
  let bridge := fun e : E × Fin (L+1) => circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let death := fun e : V × Fin (L+1) => circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  filter_upwards [ht] with M ⟨m,hm,hmax,_,hgrid⟩
  rw [graphPoissonSample_eq_projected w.2 t' m hgrid]
  unfold graphMeshClusters
  rw [← Nat.card_eq_fintype_card]
  rw [graphFKSrc_eq_marked,graphFKDst_eq_marked]
  simpa [graphPoissonMarkedOpen,bridge,death,t'] using
    fkUniformMesh_markedClusterCount m hm hmax src dst bridge death

/-- The same almost-sure ordered phase representation is a literal
intrinsic connectivity identity for all pairs of the selected
observation times and all spatial vertices. -/
theorem graphPoissonSample_connectivity_eventually_stable (src dst : E → V)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p,
      ∃ L : ℕ, ∃ t : Fin L → ℝ, StrictMono t ∧
        (∀ q ∈ Q, q ∈ Set.range t) ∧
        ∀ᶠ M : ℕ in atTop, ∀ (x y : V) (i j : Fin L),
          fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) (graphPoissonSampleOpen w.2 M)
            (x,halfOpenCircleCell M (t i)) (y,halfOpenCircleCell M (t j)) ↔
          fkIntrinsicConnected (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
            (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) t 1)) (x,i.castSucc) (y,j.castSucc) := by
  filter_upwards [markedPoissonCircle_ae_gridRep r p hp Q hQ] with w ⟨L,t,hmono,_,hq,_,ht⟩
  refine ⟨L,t,hmono,hq,?_⟩
  let t' := Fin.snoc (α := fun _ => ℝ) t 1
  let bridge := fun e : E × Fin (L+1) => circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let death := fun e : V × Fin (L+1) => circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  filter_upwards [ht] with M ⟨m,hm,hmax,hcell,hgrid⟩
  intro x y i j
  rw [← hcell i,← hcell j,graphPoissonSample_eq_projected w.2 t' m hgrid]
  have hphase (k : Fin (L+1)) : ((meshMarkedEquiv m hm hmax).symm (m k)).1 = k := by
    have he : (meshMarkedEquiv m hm hmax) ⟨k,Fin.last _⟩ = m k := meshMarkedEmbed_last m hm k
    rw [← he,Equiv.symm_apply_apply]
  have q := fkUniformMesh_markedConnected_iff m hm hmax src dst bridge death x y (m i.castSucc) (m j.castSucc)
  rw [hphase,hphase] at q
  rw [graphFKSrc_eq_marked,graphFKDst_eq_marked]
  simpa [graphPoissonMarkedOpen,bridge,death,t'] using q

end TFIMCKG
