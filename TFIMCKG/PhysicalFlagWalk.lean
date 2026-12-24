module
public import TFIMCKG.PhysicalLightConeSignal

/-! # The actual Chebyshev flag walk and its parallel geometry -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace ComplexOrder
open Polynomial
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

/-- One two-reflection walk is R U* R U, with each reversed local gate
identical to its adjoint. -/
def flagWalkRound (c : List (List I)) : List (FlagLayer I) :=
  .mirror :: (((c.map List.reverse).reverse.map FlagLayer.cells) ++ .mirror :: c.map FlagLayer.cells)

def flagWalkLayers (c : List (List I)) : ℕ → List (FlagLayer I)
  | 0 => []
  | n+1 => flagWalkRound c ++ flagWalkLayers c n

omit [Fintype I] [DecidableEq I] in
private theorem layerWord_append (a b : List (FlagLayer I)) :
    flagLayerWord (a++b) = flagLayerWord a ++ flagLayerWord b := by
  induction a with
  | nil => rfl
  | cons z a ih => cases z <;> simp [flagLayerWord,ih,List.append_assoc]
private theorem circuit_append (q : I→TFIMCellOp L) (a b : List (FlagInstruction I)) :
    flagCircuit q (a++b) = flagCircuit q a * flagCircuit q b := by
  induction a with
  | nil => simp [flagCircuit]
  | cons z a ih => cases z <;> simp [flagCircuit,ih,mul_assoc]

omit [Fintype I] [DecidableEq I] in
private theorem layerWord_cells (a : List (List I)) :
    flagLayerWord (a.map FlagLayer.cells) = a.flatten.map FlagInstruction.gate := by
  induction a with
  | nil => rfl
  | cons z a ih => simp [flagLayerWord,ih]

private theorem circuit_gateList (q : I→TFIMCellOp L) (a : List I) :
    flagCircuit q (a.map FlagInstruction.gate)=(a.map fun j => cellFlagGate j (q j)).prod := by
  induction a with
  | nil => rfl
  | cons z a ih => simp [flagCircuit,ih]

private theorem prod_rev_gate (q : I→TFIMCellOp L) (hp : ∀i,0≤q i) (a : List I) :
    (a.reverse.map (fun j => cellFlagGate j (q j))).prod=star (a.map (fun j => cellFlagGate j (q j))).prod := by
  induction a with
  | nil => simp
  | cons i a ih =>
    have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (cellFlagGate_symmetric i _ (hp i))).star_eq
    rw [List.map_reverse] at ih
    simp [List.reverse_cons,ih,star_mul,hs]

theorem flagWalkLayers_circuit (c : List (List I)) (q : I→TFIMCellOp L) (hp : ∀i,0≤q i) (n : ℕ) :
    let R := cellFlagReflect (L:=L) (Finset.univ : Finset I)
    let U := (c.flatten.map (fun j => cellFlagGate j (q j))).prod
    flagCircuit q (flagLayerWord (flagWalkLayers c n)) = (R*star U*R*U)^n := by
  let R := cellFlagReflect (L:=L) (Finset.univ : Finset I)
  let U := (c.flatten.map (fun j => cellFlagGate j (q j))).prod
  change _=(R*star U*R*U)^n
  have hround : flagCircuit q (flagLayerWord (flagWalkRound c)) = R*star U*R*U := by
    simp only [flagWalkRound,flagLayerWord,circuit_append,layerWord_append,layerWord_cells,flagCircuit,
      ← List.reverse_flatten,circuit_gateList,prod_rev_gate q hp,mul_assoc,R,U]
  induction n with
  | zero => simp [flagWalkLayers,flagLayerWord,flagCircuit]
  | succ n ih => rw [flagWalkLayers,layerWord_append,circuit_append,hround,ih,pow_succ']

omit [Fintype I] [DecidableEq I] in
theorem flagWalkLayers_size (c : List (List I)) (n : ℕ) :
    (flagWalkLayers c n).length = n*(2*c.length+2) ∧
    (flagLayerWord (flagWalkLayers c n)).length = n*(2*c.flatten.length+2) := by
  have h1 : (flagWalkRound c).length=2*c.length+2 := by simp [flagWalkRound];omega
  have h2 : (flagLayerWord (flagWalkRound c)).length=2*c.flatten.length+2 := by
    simp only [flagWalkRound,flagLayerWord,layerWord_append,layerWord_cells,← List.reverse_flatten,List.length_cons,List.length_append,List.length_map,List.length_reverse]; omega
  induction n with
  | zero => simp [flagWalkLayers,flagLayerWord]
  | succ n ih => simp only [flagWalkLayers,layerWord_append,List.length_append,h1,h2,ih.1,ih.2,Nat.succ_mul];omega

omit [Fintype I] [DecidableEq I] in
theorem flagWalkLayers_parallel (touch : I→I→Prop) (sy : ∀i j,touch i j → touch j i)
    (c : List (List I)) (hc : ∀l∈c,l.Pairwise (fun i j => ¬touch i j)) (n : ℕ) :
    ∀z∈flagWalkLayers c n,flagLayerParallel touch z := by
  have hr : ∀z∈flagWalkRound c,flagLayerParallel touch z := by
    intro z hz
    simp only [flagWalkRound,List.mem_cons,List.mem_append,List.mem_map,List.mem_reverse] at hz
    rcases hz with rfl|h|rfl|⟨w,hw,rfl⟩
    · trivial
    · obtain ⟨l,⟨w,hw,rfl⟩,rfl⟩ := h
      exact ((hc w hw).imp fun {i j} h h' => h (sy j i h')).reverse
    · trivial
    · exact hc w hw
  induction n with
  | zero => simp [flagWalkLayers]
  | succ n ih =>
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hr z h
    · exact ih z h

theorem flagCorner_polynomial (A : TFIMCellOp L) (p : ℤ[X]) (x : TFIMCellHilbert L) :
    (aeval (cellFlagCorner (I:=I) A) p) (cellFlagEmbed x) = cellFlagEmbed ((aeval A p) x) := by
  have hp (n : ℕ) (v : TFIMCellHilbert L) : ((cellFlagCorner (I:=I) A)^n) (cellFlagEmbed v) = cellFlagEmbed ((A^n) v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' A,mul_apply_eq_comp,mul_apply_eq_comp,ih]
      change cellFlagEmbed (A (cellFlagRead (I:=I) (cellFlagEmbed ((A^n) v)))) = _
      rw [cellFlagRead_embed]
  induction p using Polynomial.induction_on' with
  | add p q ih ih' =>
    rw [map_add,map_add,add_apply,add_apply,map_add,ih,ih']
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial]
    simp only [mul_apply_eq_comp,hp]
    change (a : CellFlagOp I L) (cellFlagEmbed ((A^n) x)) = cellFlagEmbed ((a : TFIMCellOp L) ((A^n) x))
    rw [intCast_apply_eq_smul,intCast_apply_eq_smul,map_zsmul]

theorem flagCorner_shifted (A : TFIMCellOp L) :
    (2:CellFlagOp I L)*cellFlagCorner A-cellFlagProject = cellFlagCorner (2*A-1) := by
  apply ContinuousLinearMap.ext; intro v
  rw [two_mul,two_mul]
  change cellFlagEmbed (A (cellFlagRead v))+cellFlagEmbed (A (cellFlagRead v))-cellFlagEmbed (cellFlagRead v) =
    cellFlagEmbed ((A (cellFlagRead v)+A (cellFlagRead v))-cellFlagRead v)
  rw [map_sub,map_add]

/-- The matrix element of the jth *actual* circuit walk between vacuum
vectors is the jth Chebyshev polynomial of the physical positive square. -/
theorem flagWalkLayers_signal_eq_chebyshev (c : List (List I)) (q : I→TFIMCellOp L)
    (hl : c.flatten.Nodup) (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1) (n : ℕ) (x y : TFIMCellHilbert L) :
    let T := (c.flatten.map q).prod
    inner ℂ (cellFlagVacuum x) (flagCircuit q (flagLayerWord (flagWalkLayers c n)) (cellFlagVacuum y)) =
      inner ℂ x ((aeval (2*(star T*T)-1) (Polynomial.Chebyshev.T ℤ (n:ℤ))) y) := by
  let F := flagCircuit q (flagLayerWord (flagWalkLayers c n))
  let T := (c.flatten.map q).prod
  let H := star T*T
  let P := cellFlagProject (I:=I) (L:=L)
  let p := Polynomial.Chebyshev.T ℤ (n:ℤ)
  have he : P*F*P = P*(aeval (cellFlagCorner (2*H-1)) p)*P := by
    dsimp only [F]; rw [flagWalkLayers_circuit c q hp n]
    have h := cellFlagWord_chebyshev q c.flatten hl hp hn n
    simpa only [flagCorner_shifted] using h
  have emb (z : TFIMCellHilbert L) : P (cellFlagEmbed z)=cellFlagEmbed z := by
    change cellFlagEmbed (cellFlagRead (I:=I) (cellFlagEmbed z)) = _; rw [cellFlagRead_embed]
  have hh := DFunLike.congr_fun he (cellFlagEmbed y)
  change P (F (P (cellFlagEmbed y))) = P ((aeval (cellFlagCorner (I:=I) (2*H-1)) p) (P (cellFlagEmbed y))) at hh
  rw [emb,flagCorner_polynomial,emb] at hh
  have hh' := congrArg (cellFlagRead (I:=I) (L:=L)) hh
  change cellFlagRead (I:=I) (cellFlagEmbed (cellFlagRead (F (cellFlagEmbed y)))) =
    cellFlagRead (I:=I) (cellFlagEmbed ((aeval (2*H-1) p) y)) at hh'
  rw [cellFlagRead_embed,cellFlagRead_embed] at hh'
  rw [cellFlagVacuum_inner]
  exact congrArg (inner ℂ x) hh'
end TFIMCKG
