module
public import TFIMCKG.PhysicalFlagCorner

/-! # The truncated local-flag circuit and its actual vector error

An arbitrary chronological gate/reflection circuit is pruned from its source.
Only gates meeting the original source or touching a previously retained gate
are kept. Global flag reflections are replaced by the exact reflection on the
tracked flags. The resulting *vector* error is at most one ground-vacuum
defect per instruction, without any norm approximation of the global
reflection or any locality assumption on the Gibbs vector.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

/-- Lists act right-to-left: the head is the latest instruction. -/
inductive FlagInstruction (I : Type*) where
  | gate : I → FlagInstruction I
  | mirror : FlagInstruction I

def flagHits (seed : I → Prop) (touch : I → I → Prop) (i : I) (t : Finset I) : Prop :=
  seed i ∨ ∃ j ∈ t, touch i j

def flagReach (seed : I → Prop) (touch : I → I → Prop) : List (FlagInstruction I) → Finset I
  | [] => ∅
  | .mirror :: l => flagReach seed touch l
  | .gate i :: l => by
    classical
    let s := flagReach seed touch l
    exact if flagHits seed touch i s then insert i s else s

def flagCircuit (q : I → TFIMCellOp L) : List (FlagInstruction I) → CellFlagOp I L
  | [] => 1
  | .mirror :: l => cellFlagReflect Finset.univ * flagCircuit q l
  | .gate i :: l => cellFlagGate i (q i) * flagCircuit q l

def flagPruned (seed : I → Prop) (touch : I → I → Prop) (q : I → TFIMCellOp L) :
    List (FlagInstruction I) → CellFlagOp I L
  | [] => 1
  | .mirror :: l => cellFlagReflect (flagReach seed touch l) * flagPruned seed touch q l
  | .gate i :: l => by
    classical
    exact if flagHits seed touch i (flagReach seed touch l) then
      cellFlagGate i (q i) * flagPruned seed touch q l else flagPruned seed touch q l

theorem cellFlagReflect_unitary (s : Finset I) : cellFlagReflect (L:=L) s ∈ unitary (CellFlagOp I L) := by
  let U := cellFlagReflect (L:=L) s
  have hs : IsSelfAdjoint U := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change (∑ t,inner ℂ (cellFlagReflect s v t) (w t)) = ∑ t,inner ℂ (v t) (cellFlagReflect s w t)
    apply Finset.sum_congr rfl; intro t _
    simp only [cellFlagReflect_apply]; split_ifs <;> simp
  have hi : U*U=1 := by
    apply ContinuousLinearMap.ext; intro v; ext1 t
    change cellFlagReflect s (cellFlagReflect s v) t=v t
    simp only [cellFlagReflect_apply]; split_ifs <;> simp
  change U ∈ unitary _
  constructor <;> rw [hs.star_eq] <;> exact hi

theorem flagPruned_unitary (seed : I → Prop) (touch : I → I → Prop) (q : I → TFIMCellOp L)
    (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1) (l : List (FlagInstruction I)) :
    flagPruned seed touch q l ∈ unitary (CellFlagOp I L) := by
  classical
  induction l with
  | nil => exact (unitary _).one_mem
  | cons op l ih =>
    cases op with
    | mirror => exact (unitary _).mul_mem (cellFlagReflect_unitary _) ih
    | gate i =>
      rw [flagPruned]; split_ifs
      · exact (unitary _).mul_mem (cellFlagGate_unitary i _ (hp i) (hn i)) ih
      · exact ih

theorem flagPruned_tracks (seed : I → Prop) (touch : I → I → Prop) (q : I → TFIMCellOp L)
    (l : List (FlagInstruction I)) (v : CellFlagHilbert I L) (hv : cellFlagsSupported ∅ v) :
    cellFlagsSupported (flagReach seed touch l) (flagPruned seed touch q l v) := by
  classical
  induction l with
  | nil => exact hv
  | cons op l ih =>
    cases op with
    | mirror => exact flagsSupported_reflect _ _ ih
    | gate i =>
      rw [flagReach,flagPruned]
      split_ifs
      · exact flagsSupported_gate _ ih _ _
      · exact ih

/-- A discarded gate commutes with the *entire* retained operator, including
tracked (but not global) reflections. -/
theorem flagGate_commute_pruned (seed : I → Prop) (touch : I → I → Prop)
    (refl : ∀ i,touch i i) (q : I → TFIMCellOp L)
    (hc : ∀ i j, ¬touch i j → Commute (q i) (q j))
    (i : I) (l : List (FlagInstruction I))
    (hsep : ∀j∈flagReach seed touch l, ¬touch i j) :
    Commute (cellFlagGate i (q i)) (flagPruned seed touch q l) := by
  classical
  induction l with
  | nil => exact Commute.one_right _
  | cons op l ih =>
    cases op with
    | mirror =>
      have hn : i ∉ flagReach seed touch l := fun h => hsep i h (refl i)
      exact (cellFlagReflect_gate_commute _ i hn _).symm.mul_right (ih hsep)
    | gate j =>
      rw [flagReach] at hsep
      rw [flagPruned]
      split_ifs with h
      · simp only [h,ite_true] at hsep
        have hne : i≠j := fun e => hsep j (Finset.mem_insert_self ..) (e ▸ refl j)
        exact (cellFlagGate_commute hne (hc _ _ (hsep _ (Finset.mem_insert_self ..)))).mul_right
          (ih (fun k hk => hsep k (Finset.mem_insert_of_mem hk)))
      · simp only [h,ite_false] at hsep
        exact ih hsep

/-- Main pruning estimate, with the true local CKG gates and vacuum. The
source observable B can be arbitrary, provided it does not excite flags,
is a contraction, and commutes with gates outside its stated source. -/
theorem flagCircuit_pruning_estimate (seed : I → Prop) (touch : I → I → Prop)
    (refl : ∀ i,touch i i) (q : I → TFIMCellOp L)
    (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1)
    (hc : ∀i j, ¬touch i j → Commute (q i) (q j))
    (B : CellFlagOp I L) (hb : ‖B‖≤1) (hseed : ∀i, ¬seed i → Commute (cellFlagGate i (q i)) B)
    (w : TFIMCellHilbert L) (hs : cellFlagsSupported ∅ (B (cellFlagVacuum w)))
    (δ : ℝ) (hδ : 0≤δ) (hd : ∀i, ‖cellFlagGate i (q i) (cellFlagVacuum w) - cellFlagVacuum w‖≤δ)
    (l : List (FlagInstruction I)) :
    ‖flagCircuit q l (B (cellFlagVacuum w)) - flagPruned seed touch q l (B (cellFlagVacuum w))‖ ≤
      (l.length:ℝ)*δ := by
  classical
  let v : CellFlagHilbert I L := cellFlagVacuum w
  have hu {T : CellFlagOp I L} (h : T ∈ unitary _) (x) : ‖T x‖ ≤ ‖x‖ := by
    refine (T.le_opNorm x).trans ?_
    rw [CStarRing.norm_of_mem_unitary h,one_mul]
  induction l with
  | nil => simp [flagCircuit,flagPruned]
  | cons op l ih =>
    let E := flagPruned seed touch q l
    let F := flagCircuit q l
    let t := flagReach seed touch l
    have hE (x) : ‖E x‖ ≤ ‖x‖ := hu (flagPruned_unitary seed touch q hp hn l) x
    have ih' : ‖F (B v)-E (B v)‖ ≤ (l.length:ℝ)*δ := ih
    have step {T : CellFlagOp I L} (h : T∈unitary _) :
        ‖T (F (B v))-T (E (B v))‖ ≤ (l.length:ℝ)*δ := by
      rw [← map_sub]; exact (hu h _).trans ih'
    have hsize : (l.length:ℝ)*δ ≤ ((op::l).length:ℝ)*δ := by simp; linarith
    cases op with
    | mirror =>
      have hz := cellFlagReflect_eq_on_tracked t (E (B v)) (flagPruned_tracks seed touch q l (B v) hs)
      change ‖cellFlagReflect Finset.univ (F (B v))-cellFlagReflect t (E (B v))‖ ≤ _
      rw [← hz]
      exact (step (cellFlagReflect_unitary _)).trans hsize
    | gate i =>
      let U := cellFlagGate i (q i)
      have hU := cellFlagGate_unitary i (q i) (hp i) (hn i)
      rw [flagPruned]; split_ifs with hkeep
      · exact (step hU).trans hsize
      · have h₀ : ¬seed i := fun h => hkeep (Or.inl h)
        have h₁ : ∀j∈t, ¬touch i j := fun j hj h => hkeep (Or.inr ⟨j,hj,h⟩)
        have hUE := flagGate_commute_pruned seed touch refl q hc i l h₁
        have hUB := hseed i h₀
        have hg : U (E (B v)) - E (B v) = E (B (U v-v)) := by
          rw [map_sub,map_sub]; exact congrArg (·-E (B v))
            ((DFunLike.congr_fun hUE.eq (B v)).trans (congrArg E (DFunLike.congr_fun hUB.eq v)))
        have hbv : ‖B (U v-v)‖≤δ := (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by simpa using hd i))
        change ‖U (F (B v))-E (B v)‖ ≤ _
        calc
          _ ≤ ‖U (F (B v))-U (E (B v))‖+‖U (E (B v))-E (B v)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (l.length:ℝ)*δ+δ := add_le_add (step hU) (hg ▸ (hE _).trans hbv)
          _ = _ := by simp; ring

end TFIMCKG
