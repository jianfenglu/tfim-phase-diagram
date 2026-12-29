module

public import TFIMCKG.Unconditional.Plus.Split
public import TFIMCKG.OrderedLocalGhostIsometry
public import TFIMCKG.OrderedDisplacedSquareIncidence
public import TFIMCKG.OrderedMeshIsingFields

/-!
# Finite boxes with a uniform field and a wall

Retaining the two lists of ghost labels allows zero-strength lists to be
removed exactly. We compare at positive uniform field and take it to zero
only in fixed boxes. The displaced domain chart lets the central spin of
the larger square correspond to any chosen spin in a smaller square.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Plus
open Filter
open scoped Classical Topology Matrix.Norms.Operator

private theorem continuous_ghost {V E H : Type} [Fintype V] [Fintype E] [Fintype H]
    (s d : E → V) (a : H → V) (J : E → ℝ) (B : ℝ → H → ℝ)
    (hB : ∀ i, Continuous (fun v => B v i)) (g : ℝ) (x : V) :
    Continuous (fun v => orderedLocalGhostQuantumMean s d a J (B v) g x) := by
  let src := ghostFieldGraphSrc s a
  let dst := ghostFieldGraphDst (H := H) d
  let A (v : ℝ) := Sum.elim J (B v)
  let Q (v : ℝ) := graphPinnedHamiltonian src dst (A v) g ∅ (extraGraphGhostSet V) true
  have hA (i : E ⊕ H) : Continuous (fun v => A v i) := by
    cases i with
    | inl => exact continuous_const
    | inr i => exact hB i
  have hQ : Continuous Q := by
    unfold Q graphPinnedHamiltonian graphTFIM
    apply Continuous.matrix_submatrix
    apply Continuous.add _ continuous_const
    apply Continuous.matrix_diagonal
    refine continuous_pi fun σ => Complex.continuous_ofReal.comp (Continuous.neg ?_)
    exact continuous_finsetSum _ fun e _ =>
      ((hA e).mul continuous_const).mul continuous_const
  have hW : Continuous (fun v => gibbsWeight (Q v)) := NormedSpace.exp_continuous.comp hQ.neg
  let S := GraphPinned (∅ : Finset (V ⊕ Unit)) (extraGraphGhostSet V) true
  have hn : Continuous (fun v => ∑ σ : S, spin (σ.val (.inl x)) *
      (gibbsWeight (Q v) σ σ).re) :=
    continuous_finsetSum _ fun σ _ => continuous_const.mul
      (Complex.continuous_re.comp (hW.matrix_elem σ σ))
  have hz : Continuous (fun v => partitionFunction (Q v)) :=
    Complex.continuous_re.comp hW.matrix_trace
  exact hn.div hz fun v =>
    (graphPinnedPartition_pos src dst (A v) g ∅ (extraGraphGhostSet V) (by simp) true).ne'

/-- A square with uniform field v and an independent strength B on each
crossing bond, using a separate label for every incidence. -/
def boxMean (R : ℕ) (K g v B : ℝ) (x : Site (2*R+1)) : ℝ :=
  orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst
    (Sum.elim id (criticalExitInner R)) (fun _ => K)
    (Sum.elim (fun _ => v) (fun _ => B)) g x

theorem continuous_boxMean (R : ℕ) (K g B : ℝ) (x : Site (2*R+1)) :
    Continuous (fun v => boxMean R K g v B x) := by
  unfold boxMean
  apply continuous_ghost
  rintro (i | i)
  · exact continuous_id
  · exact continuous_const

private theorem zero_field {V H : Type} [DecidableEq V] [Fintype H] (M : ℕ) (a : H → V) :
    orderedMeshSiteField M a (fun _ => 0) = 0 := by
  funext x
  simp [orderedMeshSiteField]

theorem boxMean_zero_bulk (R : ℕ) (K g B : ℝ) (hg : 0 < g) (x : Site (2*R+1)) :
    boxMean R K g 0 B x =
      orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst
        (criticalExitInner R) (fun _ => K) (fun _ => B) g x := by
  unfold boxMean
  refine tendsto_nhds_unique (orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0))
    ((orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0)).congr fun M => ?_)
  simp only [orderedLocalGhostMeshMean_as_Ising, orderedMeshSiteField_sum, zero_field, zero_add]

theorem boxMean_zero_wall (R : ℕ) (K g v : ℝ) (hg : 0 < g) (x : Site (2*R+1)) :
    boxMean R K g v 0 x =
      orderedLocalGhostQuantumMean (orderedRectBondSrc (n := 2*R) (h := 2*R))
        orderedRectBondDst id (fun _ => K) (fun _ => v) g x := by
  unfold boxMean
  refine tendsto_nhds_unique (orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0))
    ((orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0)).congr fun M => ?_)
  simp only [orderedLocalGhostMeshMean_as_Ising, orderedMeshSiteField_sum, zero_field, add_zero]

private theorem split_iso {V U E F X H W T : Type}
    [Fintype V] [Fintype U] [Fintype E] [Fintype F] [Fintype X] [Fintype H]
    [Fintype W] [Fintype T]
    (e : V ⊕ U ≃ W) (f : (E ⊕ F) ⊕ X ≃ T)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U)
    (src dst : T → W) (l : H → U) (c : H → W)
    (he : orderedIncidenceIso e f (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b)
      src dst) (hl : ∀ i, e (.inr (l i)) = c i)
    {K g v B : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) (hB : 0 ≤ B) (x : V) :
    orderedLocalGhostQuantumMean src dst (Sum.elim id c) (fun _ => K)
        (Sum.elim (fun _ => v) (fun _ => B)) g (e (.inl x)) ≤
    orderedLocalGhostQuantumMean s d (Sum.elim id a) (fun _ => K)
        (Sum.elim (fun _ => v) (fun _ => K)) g x := by
  let w := (Equiv.sumAssoc V U H).symm.trans (Equiv.sumCongr e (Equiv.refl _))
  let d₁ := orderedGhostPhysField (id : V → V) (Sum.elim (id : U → U) l)
  let d₂ := Sum.elim (id : W → W) c
  let b₁ : V ⊕ U ⊕ H → ℝ := Sum.elim (fun _ => v) (Sum.elim (fun _ => v) (fun _ => B))
  let b₂ : W ⊕ H → ℝ := Sum.elim (fun _ => v) (fun _ => B)
  have hd : ∀ i, e (d₁ i) = d₂ (w i) := by
    rintro (x | y | i)
    · rfl
    · rfl
    · exact hl i
  have hb : ∀ i, b₁ i = b₂ (w i) := by rintro (x | y | i) <;> rfl
  have h := orderedLocalGhostQuantumMean_iso e f w (orderedGhostPhysSrc s p a)
    (orderedGhostPhysDst d q b) src dst d₁ d₂ he hd (fun _ => K) (fun _ => K)
    b₁ b₂ (fun _ => rfl) hb g hg (.inl x)
  exact h.symm.trans_le (split_quantum s d p q a b l hK hv hB hg x)

/-- The interior mean in an enlarged box is bounded by the smaller box
with all its crossing bonds attached to the plus spin. -/
theorem outer_le_inner {r R dx dy : ℕ} (fit : OrderedDisplacedSquareFit r R dx dy)
    {K g v B : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) (hB : 0 ≤ B)
    (x : Site (2*r+1)) :
    boxMean R K g v B (orderedDisplacedDLRVertexEquiv fit (.inl x)) ≤ boxMean r K g v K x := by
  let l : CriticalSquareExit R → OrderedRectOuter (orderedDisplacedDLRCore r R dx dy) :=
    orderedDisplacedDLRWallAnchor (.pin true) fit
  exact split_iso (orderedDisplacedDLRVertexEquiv fit) (orderedDisplacedDLREdgeEquiv fit)
    orderedRectBondSrc orderedRectBondDst (orderedRectOuterSrc (P := orderedDisplacedDLRCore r R dx dy))
    (orderedRectOuterDst (P := orderedDisplacedDLRCore r R dx dy))
    (criticalExitInner r) (orderedDisplacedDLRExit fit) orderedRectBondSrc orderedRectBondDst
    l (criticalExitInner R) (orderedDisplacedDLR_incidence fit) (fun _ => rfl) hK hg hv hB x

theorem outer_le_inner_zero {r R dx dy : ℕ} (fit : OrderedDisplacedSquareFit r R dx dy)
    {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (x : Site (2*r+1)) :
    boxMean R K g 0 K (orderedDisplacedDLRVertexEquiv fit (.inl x)) ≤ boxMean r K g 0 K x := by
  refine le_of_tendsto_of_tendsto
    ((continuous_boxMean R K g K _).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0))
    ((continuous_boxMean r K g K x).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact outer_le_inner fit hK hg hv hK x

end TFIMCKG.Plus
