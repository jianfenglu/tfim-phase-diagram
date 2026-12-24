module
public import TFIMCKG.PhysicalSoftDetectability
public import TFIMCKG.CriticalTwoReflections

/-! # Explicit local flags for a sweep of positive-contraction CKG gates

Every cell owns a two-valued flag. The one-flag unitary is constructed on the
orthogonal sum of physical Hilbert spaces, with no abstract dilation or
commutativity hypothesis between different cells. For a word using each
flag at most once, vacuum compression is the actual ordered gate product.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
abbrev CellFlagHilbert (I : Type*) [Fintype I] (L : ℕ) := PiLp 2 fun _ : SpinConfig I => TFIMCellHilbert L
abbrev CellFlagOp (I : Type*) [Fintype I] (L : ℕ) := CellFlagHilbert I L →L[ℂ] CellFlagHilbert I L

/-- The off-diagonal block of the literal two-level dilation. -/
def flagCofactor (q : TFIMCellOp L) : TFIMCellOp L := CFC.sqrt (1-q*q)

private theorem cofactor_parameter (q : TFIMCellOp L) (hp : 0≤q) (hn : ‖q‖≤1) :
    0≤1-q*q := by
  have hpos : 0 ≤ q*q := by simpa only [hp.star_eq] using star_mul_self_nonneg q
  have hs : ‖q*q‖ ≤ 1 := (norm_mul_le ..).trans (by nlinarith [norm_nonneg q,sq_nonneg (1-‖q‖)])
  exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mp hs)

theorem flagCofactor_square (q : TFIMCellOp L) (hp : 0≤q) (hn : ‖q‖≤1) :
    flagCofactor q * flagCofactor q = 1-q*q :=
  CFC.sqrt_mul_sqrt_self _ (cofactor_parameter q hp hn)

theorem flagCofactor_commute {q s : TFIMCellOp L} (h : Commute q s) : Commute (flagCofactor q) s :=
  ((Commute.one_left _).sub_left (h.mul_left h)).cfcₙ_nnreal NNReal.sqrt

/-- The single-flag dilation as a linear endomorphism in the genuine Hilbert
norm: at a set flag the diagonal block is minus q. -/
def cellFlagGate (i : I) (q : TFIMCellOp L) : CellFlagOp I L :=
  let S := flagCofactor q
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun t : SpinConfig I =>
        (if t i then -(q (v t)) else q (v t)) + S (v (flip i t)))
      map_add' := by
        intro v w; ext1 t
        simp only [WithLp.ofLp_add,Pi.add_apply,map_add]
        split_ifs <;> abel
      map_smul' := by
        intro c v; ext1 t
        simp only [WithLp.ofLp_smul,Pi.smul_apply,map_smul,smul_add]
        split_ifs <;> simp }

theorem cellFlagGate_apply (i : I) (q : TFIMCellOp L) (v : CellFlagHilbert I L) (t) :
    cellFlagGate i q v t = (if t i then -(q (v t)) else q (v t)) + flagCofactor q (v (flip i t)) := rfl

private def cellFlagFlipEquiv (i : I) : SpinConfig I ≃ SpinConfig I :=
  ⟨flip i,flip i,flip_flip i,flip_flip i⟩

theorem cellFlagGate_symmetric (i : I) (q : TFIMCellOp L) (hp : 0≤q) :
    (cellFlagGate i q).IsSymmetric := by
  intro u v
  let S := flagCofactor q
  have hq := (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).isSymmetric
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1-q*q))).isSymmetric
  change (∑ t, inner ℂ ((cellFlagGate i q u) t) (v t)) = ∑ t, inner ℂ (u t) ((cellFlagGate i q v) t)
  simp only [cellFlagGate_apply,inner_add_left,inner_add_right,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro t _
    cases t i <;> simp <;> exact hq _ _
  · have hf := (cellFlagFlipEquiv i).sum_comp (fun t => inner ℂ (u t) (S (v (flip i t))))
    refine Eq.trans ?_ hf
    apply Finset.sum_congr rfl; intro t _
    change inner ℂ (S (u (flip i t))) (v t) = inner ℂ (u (flip i t)) (S (v (flip i (flip i t))))
    rw [flip_flip]
    exact hs _ _

theorem cellFlagGate_involution (i : I) (q : TFIMCellOp L) (hp : 0≤q) (hn : ‖q‖≤1) :
    cellFlagGate i q * cellFlagGate i q = 1 := by
  apply ContinuousLinearMap.ext; intro v
  ext1 t
  let S := flagCofactor q
  have hb (z) : S (S z) = z-q (q z) := DFunLike.congr_fun (flagCofactor_square q hp hn) z
  have hc (z) : S (q z) = q (S z) := DFunLike.congr_fun (flagCofactor_commute (q:=q) (.refl _)).eq z
  change cellFlagGate i q (cellFlagGate i q v) t = v t
  simp only [cellFlagGate_apply,flip_apply_same,flip_flip]
  change (if t i then -(q ((if t i then -(q (v t)) else q (v t))+S (v (flip i t)))) else
    q ((if t i then -(q (v t)) else q (v t))+S (v (flip i t))))+
    S ((if !(t i) then -(q (v (flip i t))) else q (v (flip i t)))+S (v t)) = v t
  cases t i <;> simp [map_add,map_neg,hb,hc]
  abel

theorem cellFlagGate_unitary (i : I) (q : TFIMCellOp L) (hp : 0≤q) (hn : ‖q‖≤1) :
    cellFlagGate i q ∈ unitary (CellFlagOp I L) := by
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (cellFlagGate_symmetric i q hp)).star_eq
  constructor <;> rw [hs] <;> exact cellFlagGate_involution i q hp hn

/-- All flags zero at the input. -/
def cellFlagVacuum (v : TFIMCellHilbert L) : CellFlagHilbert I L :=
  WithLp.toLp 2 (fun t : SpinConfig I => if t = (fun _ => false) then v else 0)

private theorem cellFlagWord_outside (q : I → TFIMCellOp L) (l : List I)
    (v : TFIMCellHilbert L) {i : I} (hi : i ∉ l) (t : SpinConfig I) (ht : t i = true) :
    ((l.map (fun j => cellFlagGate j (q j))).prod (cellFlagVacuum v)) t = 0 := by
  induction l generalizing t with
  | nil =>
    have hne : t ≠ (fun _ => false) := fun h => by have h' := congrFun h i; simp [ht] at h'
    simp [cellFlagVacuum,hne]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,cellFlagGate_apply]
    rw [ih hi.2 t ht,ih hi.2 (flip j t) (by simpa [flip_apply_ne hi.1] using ht)]
    simp

/-- Fresh flags give the exact vacuum-compression identity for an ordered
product; this fails in general when a previously used flag is revisited. -/
theorem cellFlagWord_vacuum_compress (q : I → TFIMCellOp L) (l : List I)
    (hl : l.Nodup) (v : TFIMCellHilbert L) :
    ((l.map (fun j => cellFlagGate j (q j))).prod (cellFlagVacuum v)) (fun _ => false) =
      (l.map q).prod v := by
  induction l with
  | nil => simp [cellFlagVacuum]
  | cons j l ih =>
    have h := List.nodup_cons.mp hl
    simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,cellFlagGate_apply,Bool.false_eq_true,ite_false]
    rw [ih h.2,cellFlagWord_outside q l v h.1 _ (by simp),map_zero,add_zero]

theorem cellFlagVacuum_inner (w : TFIMCellHilbert L) (v : CellFlagHilbert I L) :
    inner ℂ (cellFlagVacuum w) v = inner ℂ w (v (fun _ => false)) := by
  change (∑ t : SpinConfig I, inner ℂ (if t=(fun _ => false) then w else 0) (v t)) = _
  rw [Finset.sum_eq_single (fun _ : I => false)]
  · simp
  · intro t _ ht; simp [ht]
  · simp

/-- The exact ground-vacuum cost of one physical dilation; in particular a
local expectation error η only costs √(2η) in Hilbert norm. -/
theorem cellFlagGate_vacuum_cost (i : I) (q : TFIMCellOp L) (hp : 0≤q) (hn : ‖q‖≤1)
    (w : TFIMCellHilbert L) :
    ‖(cellFlagGate i q) (cellFlagVacuum w) - cellFlagVacuum w‖^2 =
      2*(inner ℂ w ((1-q) w)).re := by
  let v : CellFlagHilbert I L := cellFlagVacuum w
  let U := cellFlagGate i q
  have hflip : flip i (fun _ : I => false) ≠ (fun _ => false) := flip_ne_self _ _
  have hv : v (fun _ => false)=w := by simp [v,cellFlagVacuum]
  have hU : (U v) (fun _ => false)=q w := by
    change (cellFlagGate i q v) _ = _
    rw [cellFlagGate_apply]
    simp [v,cellFlagVacuum,hflip]
  have hnorm : ‖U v‖^2=‖v‖^2 := by
    have hh : U (U v)=v := DFunLike.congr_fun (cellFlagGate_involution i q hp hn) v
    rw [norm_sq_eq_re_inner (𝕜:=ℂ), norm_sq_eq_re_inner (𝕜:=ℂ) v]
    exact congrArg Complex.re (((cellFlagGate_symmetric i q hp) v (U v)).trans (congrArg (inner ℂ v) hh))
  have hn' : ‖v‖^2 = (inner ℂ w w).re := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact congrArg Complex.re ((cellFlagVacuum_inner w v).trans (congrArg (inner ℂ w) hv))
  have hi : (inner ℂ (U v) v).re = (inner ℂ w (q w)).re := by
    apply (inner_re_symm (𝕜:=ℂ) (U v) v).trans
    exact congrArg Complex.re ((cellFlagVacuum_inner w (U v)).trans (congrArg (inner ℂ w) hU))
  change ‖U v-v‖^2 = _
  rw [norm_sub_sq (𝕜:=ℂ)]; change ‖U v‖^2-2*(inner ℂ (U v) v).re+‖v‖^2 = _
  rw [hnorm,hn',hi]
  change _ = 2*(inner ℂ w (w-q w)).re
  rw [inner_sub_right,Complex.sub_re]; ring

end TFIMCKG
