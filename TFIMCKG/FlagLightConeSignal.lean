module
public import TFIMCKG.FlagLightConePruning

/-! # Separated signals survive the actual local-flag circuit
Forward pruning is a vector statement. An independent vacuum telescope on
the retained word, and commutation with a disjoint readout, turn it into
the two-point matrix element estimate. No vacuum invariance is posited for
the cut gates.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

private theorem flag_gate_contractive {U : CellFlagOp I L} (h : U∈unitary _) (x) :
    ‖U x‖≤‖x‖ := (U.le_opNorm x).trans (by rw [CStarRing.norm_of_mem_unitary h,one_mul])

private theorem flag_op_contractive {U : CellFlagOp I L} (h : ‖U‖≤1) (x) :
    ‖U x‖≤‖x‖ := (U.le_opNorm x).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _))

theorem flagPruned_vacuum_defect (seed : I→Prop) (touch : I→I→Prop) (q : I → TFIMCellOp L)
    (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1) (w : TFIMCellHilbert L) (δ : ℝ) (hδ : 0≤δ)
    (hd : ∀i, ‖cellFlagGate i (q i) (cellFlagVacuum w)-cellFlagVacuum w‖ ≤ δ)
    (l : List (FlagInstruction I)) :
    ‖flagPruned seed touch q l (cellFlagVacuum w)-cellFlagVacuum w‖ ≤ (l.length:ℝ)*δ := by
  classical
  induction l with
  | nil => simp [flagPruned]
  | cons op l ih =>
    let E := flagPruned seed touch q l
    let v : CellFlagHilbert I L := cellFlagVacuum w
    have step (U : CellFlagOp I L) (hu : U∈unitary _) (hd : ‖U v-v‖ ≤ δ) :
        ‖U (E v)-v‖≤((op::l).length:ℝ)*δ := by
      have h₁ : ‖U (E v)-U v‖≤(l.length:ℝ)*δ := by
        rw [← map_sub]; exact (flag_gate_contractive hu _).trans ih
      exact (norm_sub_le_norm_sub_add_norm_sub _ (U v) _).trans
        ((add_le_add h₁ hd).trans_eq (by simp; ring))
    cases op with
    | mirror =>
      let t := flagReach seed touch l
      have hh : cellFlagReflect t v = v := cellFlagReflect_fix_vacuum t w
      have hh' : ‖cellFlagReflect t v-v‖≤δ := by rw [hh,sub_self,norm_zero]; exact hδ
      exact step (cellFlagReflect t) (cellFlagReflect_unitary t) hh'
    | gate i =>
      rw [flagPruned]; split_ifs
      · exact step (cellFlagGate i (q i)) (cellFlagGate_unitary i (q i) (hp i) (hn i)) (hd i)
      · exact ih.trans (by simp;linarith)

theorem commute_flagPruned_of_far (A : CellFlagOp I L) (seed : I→Prop) (touch : I→I→Prop) (q : I→TFIMCellOp L)
    (l : List (FlagInstruction I)) (hm : ∀s : Finset I, Commute A (cellFlagReflect s))
    (hg : ∀i∈flagReach seed touch l, Commute A (cellFlagGate i (q i))) :
    Commute A (flagPruned seed touch q l) := by
  classical
  induction l with
  | nil => exact Commute.one_right _
  | cons op l ih =>
    cases op with
    | mirror => exact (hm _).mul_right (ih hg)
    | gate i =>
      rw [flagPruned]; rw [flagReach] at hg
      split_ifs with h
      · simp only [h,ite_true] at hg
        exact (hg _ (Finset.mem_insert_self ..)).mul_right (ih (fun j hj => hg _ (Finset.mem_insert_of_mem hj)))
      · simp only [h,ite_false] at hg
        exact ih hg

/-- The local circuit form of (13), before combining the Chebyshev coefficients.
The only readout condition is disjointness in the operational form: it must
commute with the retained gates, never with unretained gates. -/
theorem flagCircuit_separated_signal (seed : I→Prop) (touch : I→I→Prop)
    (refl : ∀i,touch i i) (q : I→TFIMCellOp L) (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1)
    (hc : ∀i j, ¬touch i j → Commute (q i) (q j))
    (A B : CellFlagOp I L) (ha : ‖A‖≤1) (hb : ‖B‖≤1) (hseed : ∀i, ¬seed i → Commute (cellFlagGate i (q i)) B)
    (w : TFIMCellHilbert L) (hw : ‖cellFlagVacuum (I:=I) w‖≤1)
    (hs : cellFlagsSupported ∅ (B (cellFlagVacuum w)))
    (δ : ℝ) (hδ : 0≤δ) (hd : ∀i, ‖cellFlagGate i (q i) (cellFlagVacuum w)-cellFlagVacuum w‖≤δ)
    (l : List (FlagInstruction I)) (hm : ∀s : Finset I, Commute A (cellFlagReflect s))
    (hg : ∀i∈flagReach seed touch l, Commute A (cellFlagGate i (q i))) :
    let Ψ : CellFlagHilbert I L := cellFlagVacuum w
    ‖inner ℂ (A Ψ) (flagCircuit q l (B Ψ)) - inner ℂ (A Ψ) (B Ψ)‖ ≤ 2*(l.length:ℝ)*δ := by
  let Ψ : CellFlagHilbert I L := cellFlagVacuum w
  let F := flagPruned seed touch q l
  let U := flagCircuit q l
  have hF := flagPruned_unitary seed touch q hp hn l
  have hfwd : ‖U (B Ψ)-F (B Ψ)‖≤(l.length:ℝ)*δ := flagCircuit_pruning_estimate seed touch refl q hp hn hc B hb hseed w hs δ hδ hd l
  have hvac := flagPruned_vacuum_defect seed touch q hp hn w δ hδ hd l
  have hA : Commute A F := commute_flagPruned_of_far A seed touch q l hm hg
  have hmv : F (A Ψ)=A (F Ψ) := DFunLike.congr_fun hA.eq.symm Ψ
  have hfid : inner ℂ (F (A Ψ)) (F (B Ψ))=inner ℂ (A Ψ) (B Ψ) := by
    have hcon : star F (F (B Ψ))=B Ψ := DFunLike.congr_fun hF.1 (B Ψ)
    exact ((F.adjoint_inner_right (A Ψ) (F (B Ψ))).symm).trans (congrArg (inner ℂ (A Ψ)) hcon)
  have h1 : ‖inner ℂ (A Ψ) (U (B Ψ))-inner ℂ (A Ψ) (F (B Ψ))‖≤(l.length:ℝ)*δ := by
    rw [← inner_sub_right]; refine (norm_inner_le_norm ..).trans ?_
    exact (mul_le_mul_of_nonneg_right ((flag_op_contractive ha Ψ).trans hw) (norm_nonneg _)).trans (by simpa using hfwd)
  have h2 : ‖inner ℂ (A Ψ) (F (B Ψ))-inner ℂ (A Ψ) (B Ψ)‖≤(l.length:ℝ)*δ := by
    rw [← hfid,←inner_sub_left,hmv,←map_sub]
    refine (norm_inner_le_norm ..).trans ?_
    have hfb := (flag_gate_contractive hF (B Ψ)).trans ((flag_op_contractive hb Ψ).trans hw)
    refine (mul_le_mul_of_nonneg_left hfb (norm_nonneg _)).trans ?_
    rw [mul_one]
    apply (flag_op_contractive ha _).trans
    rw [norm_sub_rev]; exact hvac
  change ‖inner ℂ (A Ψ) (U (B Ψ))-inner ℂ (A Ψ) (B Ψ)‖≤_
  apply (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (A Ψ) (F (B Ψ))) _).trans
  linarith

end TFIMCKG
