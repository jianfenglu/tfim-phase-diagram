module
public import TFIMCKG.PhysicalSweepRayleigh
/-! # Vacuum error for the cut walk measured in the original Gibbs vector
Every local cut gate is close on the vacuum, not necessarily Gibbs-preserving.
The telescoped error bounds the spurious ground-state amplitude of each mode. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial
variable {I : Type*} [Fintype I] [DecidableEq I] {L r : ℕ}

theorem flagCircuit_vacuum_word (q : I→TFIMCellOp L) (hp : ∀i,0≤q i) (hn : ∀i,‖q i‖≤1)
    (Ω : TFIMCellHilbert L) {δ : ℝ} (hδ : 0≤δ)
    (hd : ∀i,‖cellFlagGate i (q i) (cellFlagVacuum Ω)-cellFlagVacuum Ω‖≤δ)
    (l : List (FlagInstruction I)) :
    flagCircuit q l∈unitary (CellFlagOp I L) ∧
    ‖flagCircuit q l (cellFlagVacuum Ω)-cellFlagVacuum Ω‖≤(l.length:ℝ)*δ := by
  induction l with
  | nil => exact ⟨(unitary _).one_mem,by simp [flagCircuit]⟩
  | cons op l ih =>
    let Ψ := cellFlagVacuum (I:=I) Ω
    have step (U : CellFlagOp I L) (hu : U∈unitary _) (he : ‖U Ψ-Ψ‖≤δ) :
        U*flagCircuit q l∈unitary (CellFlagOp I L) ∧
        ‖U (flagCircuit q l Ψ)-Ψ‖≤((op::l).length:ℝ)*δ := by
      refine ⟨(unitary _).mul_mem hu ih.1,?_⟩
      have hg : ‖U (flagCircuit q l Ψ)-U Ψ‖≤(l.length:ℝ)*δ := by
        rw [←map_sub]; refine (U.le_opNorm _).trans ?_
        rw [CStarRing.norm_of_mem_unitary hu,one_mul]; exact ih.2
      exact (norm_sub_le_norm_sub_add_norm_sub _ (U Ψ) _).trans
        ((add_le_add hg he).trans_eq (by simp; ring))
    cases op with
    | mirror => exact step _ (cellFlagReflect_unitary Finset.univ) (by
        change ‖cellFlagReflect _ (cellFlagVacuum Ω)-cellFlagVacuum Ω‖≤δ
        rw [cellFlagReflect_fix_vacuum,sub_self,norm_zero]; exact hδ)
    | gate i => exact step _ (cellFlagGate_unitary i _ (hp i) (hn i)) (hd i)

theorem tfim_chebyshev_vacuum_at (K g B η : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (c : List (List (SpinCellLabel L r))) (hnd : c.flatten.Nodup) (n : ℕ)
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤η)
    (Y : TFIMCellHilbert L) (hY : ‖Y‖≤1) :
    let T := tfimCutSweep b hr hL K g B c
    let Ω := tfimGaussianGibbsVector L b K g
    ‖inner ℂ Ω ((aeval (2*(star T*T)-1) (Chebyshev.T ℤ (n:ℤ))) Y) - inner ℂ Ω Y‖ ≤
      n*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*η) := by
  let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
  let f := fun u => physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
  let Ω := tfimGaussianGibbsVector L b K g
  let Ψ := cellFlagVacuum (I:=SpinCellLabel L r) Ω
  let Φ := cellFlagVacuum (I:=SpinCellLabel L r) Y
  let l := flagLayerWord (flagWalkLayers c n)
  let U := flagCircuit q l
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hd (i) : ‖cellFlagGate i (q i) Ψ-Ψ‖≤Real.sqrt (2*η) := by
    apply Real.le_sqrt_of_sq_le
    rw [cellFlagGate_vacuum_cost i (q i) (h i).1 (h i).2.1 Ω]
    have hreplace : (1-q i) Ω = (f i-q i) Ω := by
      change Ω-q i Ω=f i Ω-q i Ω; rw [show f i Ω=Ω from physicalFullCellUpdate_gibbsVector hr hL i b K g k]
    have hnorm : ‖(1-q i) Ω‖≤η := by rw [hreplace]; refine ((f i-q i).le_opNorm Ω).trans ?_; rw [hΩ,mul_one]; exact (h i).2.2
    have hh := (Complex.re_le_norm (inner ℂ Ω ((1-q i) Ω))).trans (norm_inner_le_norm ..)
    rw [hΩ,one_mul] at hh; linarith
  have hu := flagCircuit_vacuum_word q (fun i => (h i).1) (fun i => (h i).2.1) Ω (Real.sqrt_nonneg _) hd l
  have hfid : inner ℂ (U Ψ) (U Φ) = inner ℂ Ψ Φ := by
    have hcon : star U (U Φ)=Φ := DFunLike.congr_fun hu.1.1 Φ
    exact ((U.adjoint_inner_right Ψ (U Φ)).symm).trans (congrArg (inner ℂ Ψ) hcon)
  have hraw : ‖inner ℂ Ψ (U Φ) - inner ℂ Ψ Φ‖≤(l.length:ℝ)*Real.sqrt (2*η) := by
    rw [←hfid,←inner_sub_left]
    refine (norm_inner_le_norm ..).trans ?_
    have hΦ : ‖U Φ‖≤1 := by
      refine (U.le_opNorm Φ).trans ?_; rw [CStarRing.norm_of_mem_unitary hu.1,one_mul,cellFlagVacuum_norm]; exact hY
    apply (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _)).trans
    rw [mul_one,norm_sub_rev]; exact hu.2
  dsimp only [U,Ψ,Φ,l] at hraw
  rw [flagWalkLayers_signal_eq_chebyshev c q hnd (fun i => (h i).1) (fun i => (h i).2.1) n Ω Y,cellFlagVacuum_inner,
    show (cellFlagVacuum (I:=SpinCellLabel L r) Y) (fun _ => false)=Y from cellFlagRead_embed (I:=SpinCellLabel L r) Y,
    (flagWalkLayers_size c n).2] at hraw
  push_cast at hraw
  exact hraw
end TFIMCKG
