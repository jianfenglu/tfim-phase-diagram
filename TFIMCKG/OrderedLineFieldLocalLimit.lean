module
public import TFIMCKG.OrderedGhostRowBudget

/-! Actual fixed-box ghost boundary response: finite quantum means
receive the exact moving-time Trotter line field limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

variable {V E H Hp Hf : Type*} [Fintype V] [Fintype E] [Fintype H] [Fintype Hp] [Fintype Hf]

def orderedLocalGhostMeshMean (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (x : V) (k : Fin (M+1)) : ℝ :=
  fkFreeAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
    (ghostTrotterStrength M J g B) (fun a =>
      if fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) a (.inr ()) (.inl (x,k))
      then 1 else 0)

def orderedLocalGhostQuantumMean (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (x : V) : ℝ :=
  graphPinnedQuantumMean (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    (Sum.elim J B) g ∅ (extraGraphGhostSet V) true (fun a => spin (a (.inl x)))

theorem orderedLocalGhostMeshMean_tendsto (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (hg : 0 < g) (x : V)
    (k : (M : ℕ) → Fin (M+1)) :
    Tendsto (fun M => orderedLocalGhostMeshMean M s d h J B g x (k M)) atTop
      (𝓝 (orderedLocalGhostQuantumMean s d h J B g x)) := by
  apply (ghost_trotterMean_tendsto_pinnedQuantum s d h J B g hg x).congr
  intro M
  exact (ghostTrotterConnection_eq_timeZero M s d h J g B x (k M)).symm

theorem orderedLocalGhostMeshMean_continuous_line (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : ℝ → H → ℝ) (hB : ∀ j, Continuous (fun t => B t j)) (g : ℝ)
    (x : V) (i : Fin (M+1)) :
    Continuous (fun t => orderedLocalGhostMeshMean M s d h J (B t) g x i) := by
  let src := ghostTrotterSrc (n := M) s h
  let dst := ghostTrotterDst (H := H) (n := M) d
  let W := fun t => ghostTrotterStrength (V := V) M J g (B t)
  unfold orderedLocalGhostMeshMean
  simp_rw [fk_ghostConnection_eq_plusMean]
  have hW (a : GhostTrotterVertex V M → Bool) :
      Continuous (fun t => fkSpinWeight src dst (W t) a) := by
    unfold fkSpinWeight
    apply continuous_finsetProd
    intro e _
    have he : Continuous (fun t => W t e) := by
      rcases e with e|⟨j,k⟩
      · exact continuous_const
      · exact (hB j).div_const _
    exact ((he.mul continuous_const).mul continuous_const).rexp
  have hN (a : GhostTrotterVertex V M → Bool) :
      Continuous (fun t => if a (.inr ()) then spin (a (.inl (x,i))) *
        fkSpinWeight src dst (W t) a else 0) := by
    cases hh : a (.inr ()) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact continuous_const
    · exact continuous_const.mul (hW a)
  have hD (a : GhostTrotterVertex V M → Bool) :
      Continuous (fun t => if a (.inr ()) then fkSpinWeight src dst (W t) a else 0) := by
    cases hh : a (.inr ()) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact continuous_const
    · exact hW a
  apply Continuous.div
  · exact continuous_finsetSum _ (fun a _ => hN a)
  · exact continuous_finsetSum _ (fun a _ => hD a)
  · intro t
    have hw (a : GhostTrotterVertex V M → Bool) : 0 < fkSpinWeight src dst (W t) a :=
      Finset.prod_pos (fun e _ => Real.exp_pos _)
    have hpos : 0 < (∑ a : GhostTrotterVertex V M → Bool,
        if a (.inr ()) then fkSpinWeight src dst (W t) a else 0) := by
      apply (hw (fun _ => true)).trans_le
      simpa using Finset.single_le_sum
        (f := fun a : GhostTrotterVertex V M → Bool => if a (.inr ()) then fkSpinWeight src dst (W t) a else 0)
        (fun a _ => by split_ifs <;> first | exact (hw a).le | rfl)
        (Finset.mem_univ (fun _ => true))
    convert hpos.ne' using 1
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- A finite physical local ghost mean is a normalized connection
probability and stays in [0,1], uniformly over the mesh. -/
theorem orderedLocalGhostMeshMean_mem_Icc (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (x : V) (k : Fin (M+1))
    (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e) (hg : 0 < g) :
    orderedLocalGhostMeshMean M s d h J B g x k ∈ Set.Icc (0:ℝ) 1 := by
  let s' : GraphFKEdge V E M → GhostTrotterVertex V M := Sum.inl ∘ graphFKSrc (M := M) s
  let d' : GraphFKEdge V E M → GhostTrotterVertex V M := Sum.inl ∘ graphFKDst (M := M) d
  let u := fun e : H × Fin (M+1) => (Sum.inl (h e.1,e.2) : GhostTrotterVertex V M)
  let v := fun _ : H × Fin (M+1) => (Sum.inr () : GhostTrotterVertex V M)
  let J' := graphFKCoupling (V := V) M J g
  let D := ghostLineMeshDirections M B
  have hh (e : GhostTrotterEdge V E H M) : 0 ≤ fkAddGhostCoupling J' D 1 e := by
    rcases e with e|⟨j,k⟩
    · exact graphFKCoupling_nonneg M J g hg hJ e
    · have h0 : 0 ≤ B j := hB j
      unfold fkAddGhostCoupling D ghostLineMeshDirections
      simp only [Sum.elim_inr,one_mul]
      exact div_nonneg h0 (by positivity)
  have hprob := fkGhostConditionalConnection_mem_Icc s' d' u v J' D (fun _ => True) 1
    hh (.inr ()) (.inl (x,k))
  have hs : Sum.elim s' u = ghostTrotterSrc s h := by funext e; cases e <;> rfl
  have hd : Sum.elim d' v = ghostTrotterDst d := by funext e; cases e <;> rfl
  have hK : fkAddGhostCoupling J' D 1 = ghostTrotterStrength M J g B := by
    funext e
    rcases e with e|⟨j,k⟩
    · rfl
    · simp [fkAddGhostCoupling,D,ghostLineMeshDirections,ghostTrotterStrength,one_mul]
  unfold orderedLocalGhostMeshMean
  unfold fkGhostConditionalConnection at hprob
  dsimp only at hprob
  rw [hs,hd,hK] at hprob
  simp only [true_and,ite_true] at hprob
  unfold fkFreeAverage fkFreePartition
  convert hprob using 2
  all_goals
    apply Finset.sum_congr (by ext; simp)
    intro a _
    first | rfl | split <;> simp_all

/-- The true plus/free response at a fixed finite box, both in the
mesh and in the quantum limit. The two field families can have
different labels (line only, and line plus boundary vertices). -/
theorem orderedLocalLineResponse_tendsto (s d : E → V) (hplus : Hp → V) (hfree : Hf → V)
    (J : E → ℝ) (Bplus : Hp → ℝ) (Bfree : Hf → ℝ)
    (g : ℝ) (hg : 0 < g) (x : V) (k : (M : ℕ) → Fin (M+1)) :
    Tendsto (fun M => orderedLocalGhostMeshMean M s d hplus J Bplus g x (k M) -
        orderedLocalGhostMeshMean M s d hfree J Bfree g x (k M)) atTop
      (𝓝 (orderedLocalGhostQuantumMean s d hplus J Bplus g x -
        orderedLocalGhostQuantumMean s d hfree J Bfree g x)) :=
  (orderedLocalGhostMeshMean_tendsto s d hplus J Bplus g hg x k).sub
    (orderedLocalGhostMeshMean_tendsto s d hfree J Bfree g hg x k)

end TFIMCKG
