module
public import TFIMCKG.PhysicalCellSweep
public import TFIMCKG.CriticalSoftDetectability
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Soft detectability for the actual cut cell sweep
This supplies all of the operator hypotheses in the elementary finite sweep
lemma from the physical CKG gate and its positive complementary square root.
For any injective list of distinct lattice cells the only cost is a universal
overlap constant.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
variable {L r : ℕ}

private theorem sqrt_contract {q : TFIMCellOp L} (hq : 0 ≤ q) (hn : ‖q‖≤1) :
    ‖CFC.sqrt q‖ ≤ 1 := by rw [CFC.norm_sqrt q hq]; exact Real.sqrt_le_one.mpr hn

private theorem vec_contract {q : TFIMCellOp L} (hn : ‖q‖≤1) (x) : ‖q x‖ ≤ ‖x‖ :=
  (q.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _))

private theorem step_loss {q : TFIMCellOp L} (hq : 0≤q) (hn : ‖q‖≤1) (x : TFIMCellHilbert L) :
    ‖CFC.sqrt (1-q) x‖ ≤ Real.sqrt (‖x‖^2-‖q x‖^2) ∧
    ‖q x-x‖ ≤ Real.sqrt (‖x‖^2-‖q x‖^2) := by
  let := InnerProductSpace.rclikeToReal ℂ (TFIMCellHilbert L)
  let := IsScalarTower.restrictScalars ℝ ℂ (TFIMCellHilbert L)
  have he : 0 ≤ 1-q := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg q hq).mp hn)
  let R := CFC.sqrt (1-q)
  let S := CFC.sqrt q
  have hR := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1-q))).isSymmetric
  have hS := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg q)).isSymmetric
  apply critical_soft_step_of_square_roots (q.toLinearMap.restrictScalars ℝ)
    (R.toLinearMap.restrictScalars ℝ) (S.toLinearMap.restrictScalars ℝ) hR.restrictScalars hS.restrictScalars
  · intro v; exact DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self (1-q) he) v
  · intro v; exact DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self q hq) v
  · exact vec_contract (sqrt_contract hq hn)

private theorem energy_sqrt (q : TFIMCellOp L) (hq : 0≤q) (hn : ‖q‖≤1) (x : TFIMCellHilbert L) :
    (inner ℂ x ((1-q) x)).re = ‖CFC.sqrt (1-q) x‖^2 := by
  have he : 0 ≤ 1-q := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg q hq).mp hn)
  let R := CFC.sqrt (1-q)
  have hR := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1-q))).isSymmetric
  have hsq : R (R x)=(1-q) x := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self (1-q) he) x
  rw [← hsq]
  calc
    _ = (inner ℂ (R x) (R x)).re := congrArg Complex.re (hR x (R x)).symm
    _ = _ := (norm_sq_eq_re_inner (𝕜:=ℂ) (R x)).symm

private theorem count_index_overlap {L r n : ℕ} (b : Boundary) (hr : 0<r) (hL : r≤L)
    (f : ℕ → SpinCellLabel L r) (hi : Function.Injective (fun i : Fin n => f i))
    (s : Finset (Fin n)) (u : SpinCellLabel L r)
    (hmem : ∀ i ∈ s, f i = u ∨ ¬Disjoint (spinCellPadded b hr hL u) (spinCellPadded b hr hL (f i))) :
    s.card ≤ 29^2+1 := by
  classical
  let Z := (Finset.univ : Finset (SpinCellLabel L r)).filter fun v =>
    ¬Disjoint (spinCellPadded b hr hL u) (spinCellPadded b hr hL v)
  have hm : Set.MapsTo (fun i : Fin n => f i) s (insert u Z : Finset _) := by
    intro i h
    rcases hmem i h with he|he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  exact (Finset.card_le_card_of_injOn _ hm hi.injOn).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (spinCellPadded_overlap_card b hr hL u) 1))

/-- The physical soft sweep with the normalization supplied by the same
cell contraction certificate as the light cone. -/
theorem tfim_physical_soft_detectability_at (K g : ℝ) {L r : ℕ}
    (hr : 0<r) (hL : r≤L) (b : Boundary) (k : ℝ) (n : ℕ)
    (f : ℕ → SpinCellLabel L r) (hi : Function.Injective (fun i : Fin n => f i))
    (y : ℕ → TFIMCellHilbert L)
    (hb : ∀u : SpinCellLabel L r,
      let q := physicalCellUpdate hr hL u k (fun x => tfimSiteCutParent L b K g x r)
      0≤q ∧ ‖q‖≤1) :
    let q := fun j => physicalCellUpdate hr hL (f j) k (fun x => tfimSiteCutParent L b K g x r)
    (∀ j, y (j+1)=q j (y j)) →
    (∑ j ∈ Finset.range n, (inner ℂ (y n) ((1-q j) (y n))).re) ≤
      (((29^2+1 : ℕ) : ℝ))^2*(‖y 0‖^2-‖y n‖^2) := by
  classical
  let q := fun j => physicalCellUpdate hr hL (f j) k (fun x => tfimSiteCutParent L b K g x r)
  let R := fun j => CFC.sqrt (1-q j)
  let meets := fun i j => ¬ Disjoint (spinCellPadded b hr hL (f i)) (spinCellPadded b hr hL (f j))
  have hq (i) : 0≤q i ∧ ‖q i‖≤1 := hb (f i)
  have hrn (i) : ‖R i‖≤1 := by
    have hp : 0≤1-q i := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (hq i).1).mp (hq i).2)
    apply sqrt_contract hp
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (1-q i) hp).mpr (sub_le_self _ (hq i).1)
  have hc (i j) (ha : Commute (q i) (q j)) : Commute (R i) (q j) :=
    ((Commute.one_left _).sub_left ha).cfcₙ_nnreal NNReal.sqrt
  change (∀ j, y (j+1) = q j (y j)) → _
  intro hy
  have hz (j) := step_loss (hq j).1 (hq j).2 (y j)
  have he (j) := energy_sqrt (q j) (hq j).1 (hq j).2 (y n)
  change (∑ j ∈ Finset.range n, (inner ℂ (y n) ((1-q j) (y n))).re) ≤ _
  simp_rw [he]
  have := IsScalarTower.restrictScalars ℝ ℂ (TFIMCellHilbert L)
  apply critical_soft_detectability_of_norm_bounds (fun j => (q j).toLinearMap.restrictScalars ℝ)
    (fun j => (R j).toLinearMap.restrictScalars ℝ) y meets n (29^2+1)
    (fun i => vec_contract (hq i).2) (fun i => vec_contract (hrn i))
  · intro j v; exact DFunLike.congr_fun (hc j j (.refl _)).eq v
  · intro i j _ hnm v
    have hd : Disjoint (spinCellPadded b hr hL (f i)) (spinCellPadded b hr hL (f j)) := not_not.mp hnm
    exact DFunLike.congr_fun (hc i j (physicalCutCellUpdate_commute hr hL b K g k hd)).eq v
  · exact hy
  · intro j; exact (hz j).1.trans_eq (by rw [hy])
  · intro j; exact (hz j).2.trans_eq (by rw [hy])
  · intro i
    apply count_index_overlap b hr hL f hi _ (f i)
    intro j hj
    rcases (Finset.mem_filter.mp hj).2.2 with rfl|hij
    · exact Or.inl rfl
    · exact Or.inr hij
  · intro j
    apply count_index_overlap b hr hL f hi _ (f j)
    intro i hi'
    rcases (Finset.mem_filter.mp hi').2.2 with rfl|hij
    · exact Or.inl rfl
    · exact Or.inr fun dis => hij dis.symm

/-- The original CKG cut-cell form obeys (14). All cell positivity, square-root
commutation and row/column overlap facts are discharged. The input sequence
may enumerate the cells in any order, and may be any injective sub-sweep. -/
theorem tfim_physical_soft_detectability (K g : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ {L r : ℕ} (hr : 0<r) (hL : r≤L) (b : Boundary)
      (n : ℕ) (f : ℕ → SpinCellLabel L r) (_hi : Function.Injective (fun i : Fin n => f i))
      (y : ℕ → TFIMCellHilbert L),
      let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
      let q := fun j => physicalCellUpdate hr hL (f j) k (fun x => tfimSiteCutParent L b K g x r)
      (∀ j, y (j+1)=q j (y j)) →
      (∑ j ∈ Finset.range n, (inner ℂ (y n) ((1-q j) (y n))).re) ≤
        (((29^2+1 : ℕ) : ℝ))^2*(‖y 0‖^2-‖y n‖^2) := by
  obtain ⟨B,C,a,hB,_,_,h⟩ := tfim_physical_cell_sweep K g
  refine ⟨B,hB,?_⟩
  intro L r hr hL b n f hi y
  exact tfim_physical_soft_detectability_at K g hr hL b _ n f hi y (fun u =>
    ⟨((h hr hL b []).1 u).2.2.1,((h hr hL b []).1 u).2.2.2.1⟩)
end TFIMCKG
