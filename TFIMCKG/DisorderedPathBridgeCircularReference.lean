module
public import TFIMCKG.DisorderedPathBridgeFlipCount
/-! The exactly normalized single-spin circular reference has expected
fine-edge flips at most (g\tanh g), uniformly in the mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

theorem disorderedCircleWeight_sum (M : ℕ) (δ : ℝ) :
    (∑ w : Fin (M+1)→Bool, disorderedCircleWeight δ w)=
      2*Real.cosh (((M:ℝ)+1)*δ) := by
  let T := disorderedSingleSpinTransfer δ
  let e : Bool × (Fin M→Bool) ≃ (Fin (M+1)→Bool) := Fin.consEquiv (fun _=>Bool)
  let f (p : Bool×(Fin M→Bool)) := matrixPathWeight T M p.1 p.1 p.2
  calc
    _ = ∑ p : Bool×(Fin M→Bool),f p := by
      symm
      apply Fintype.sum_equiv e
      intro p
      exact matrixPathWeight_eq_cyclicProduct T M p.1 p.2
    _ = ∑ a : Bool,(T^(M+1)) a a := by
      rw [Fintype.sum_prod_type]
      simp_rw [matrix_pow_apply_eq_sum_paths]
      rfl
    _ = _ := by
      unfold T
      rw [disorderedSingleSpinTransfer_pow]
      simp [Fintype.sum_bool,disorderedSingleSpinTransfer,transverseKernelFactor,Nat.cast_add,Nat.cast_one]

theorem disorderedCircleWeight_nonneg (M : ℕ) (δ : ℝ) (hδ : 0≤δ) (w : Fin (M+1)→Bool) :
    0≤disorderedCircleWeight δ w := by
  unfold disorderedCircleWeight
  apply Finset.prod_nonneg
  intro i _
  change 0≤transverseKernelFactor δ (w i) (w (i+1))
  unfold transverseKernelFactor
  split
  · exact (Real.cosh_pos _).le
  · exact Real.sinh_nonneg_iff.mpr hδ

theorem disorderedCircleWeight_rotate {M : ℕ} (δ : ℝ) (w : Fin (M+1)→Bool)
    (j : Fin (M+1)) :
    disorderedCircleWeight δ (fun k=>w (k+j))=disorderedCircleWeight δ w := by
  unfold disorderedCircleWeight
  simp_rw [show ∀ k : Fin (M+1), k+1+j=k+j+1 by intro k; ac_rfl]
  exact Equiv.prod_comp (Equiv.addRight j) (fun k=>disorderedSingleSpinTransfer δ (w k) (w (k+1)))

theorem disorderedCircleWeight_mark_eq_zero (M : ℕ) (δ : ℝ) (j : Fin (M+1)) :
    (∑ w : Fin (M+1)→Bool, if w j≠w (j+1) then disorderedCircleWeight δ w else 0) =
      ∑ w : Fin (M+1)→Bool, if w 0≠w ((0:Fin (M+1))+1) then disorderedCircleWeight δ w else 0 := by
  let e : (Fin (M+1)→Bool)≃(Fin (M+1)→Bool) :=
    ((Equiv.addRight j).arrowCongr (Equiv.refl Bool)).symm
  apply Fintype.sum_equiv e
  intro w
  have he : e w=(fun k=>w (k+j)) := rfl
  rw [he,disorderedCircleWeight_rotate]
  simp only [zero_add,add_comm 1 j]

def disorderedCircleReference (M : ℕ) (δ : ℝ) (w : Fin (M+1)→Bool) : ℝ :=
  disorderedCircleWeight δ w / (2*Real.cosh (((M:ℝ)+1)*δ))

theorem disorderedCircleReference_sum (M : ℕ) (δ : ℝ) :
    ∑ w, disorderedCircleReference M δ w=1 := by
  unfold disorderedCircleReference
  rw [←Finset.sum_div,disorderedCircleWeight_sum,div_self]
  positivity

def disorderedCircleFlipNumber {M : ℕ} (w : Fin (M+1)→Bool) : ℝ :=
  ∑ j, if w j≠w (j+1) then (1:ℝ) else 0

theorem disorderedCircleReference_flip_mean (M : ℕ) (δ : ℝ) (hδ : 0≤δ) :
    (∑ w,disorderedCircleReference M δ w * disorderedCircleFlipNumber w) ≤
      (((M:ℝ)+1)*δ)*Real.tanh (((M:ℝ)+1)*δ) := by
  unfold disorderedCircleFlipNumber disorderedCircleReference
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j : Fin (M+1)) :
      (∑ w : Fin (M+1)→Bool,
        (disorderedCircleWeight δ w / (2*Real.cosh (((M:ℝ)+1)*δ))) *
          (if w j≠w (j+1) then (1:ℝ) else 0)) ≤ δ*Real.tanh (((M:ℝ)+1)*δ) := by
    have he : (∑ w : Fin (M+1)→Bool,
        (disorderedCircleWeight δ w / (2*Real.cosh (((M:ℝ)+1)*δ))) *
          (if w j≠w (j+1) then (1:ℝ) else 0)) =
        (∑ w : Fin (M+1)→Bool, if w j≠w (j+1) then disorderedCircleWeight δ w else 0) /
          (2*Real.cosh (((M:ℝ)+1)*δ)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    rw [he,disorderedCircleWeight_mark_eq_zero]
    exact disorderedCircleWeight_mark_le M δ hδ
  calc
    _ ≤ ∑ _j : Fin (M+1), δ*Real.tanh (((M:ℝ)+1)*δ) := Finset.sum_le_sum (fun j _=>h j)
    _ = _ := by simp [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

end TFIMCKG
