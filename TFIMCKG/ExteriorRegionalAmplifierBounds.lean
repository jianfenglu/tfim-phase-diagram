module
public import TFIMCKG.ExteriorObservableAmplification
public import TFIMCKG.ExteriorCommutatorTwirl
public import TFIMCKG.RegionalColumnReindex

/-! An explicit finite-block amplification bound, depending only on the
active dimension. No estimate uses the cardinality of the idle factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {n a : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a]

private def regionalIdleColumn (i : a) : Matrix (a×n) n ℂ :=
  fun u v=>if u.1=i then (1:Matrix n n ℂ) u.2 v else 0

private theorem regionalIdleColumn_adj_mul (i : a) :
    (regionalIdleColumn (n:=n) i)ᴴ * regionalIdleColumn (n:=n) i=(1:Matrix n n ℂ) := by
  ext u v
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [regionalIdleColumn,Matrix.one_apply,apply_ite (starRingEnd ℂ),eq_comm]
  · intro k _ hk
    simp [regionalIdleColumn,hk]
  · simp

private theorem regionalIdleColumn_norm (i : a) : ‖regionalIdleColumn (n:=n) i‖≤1 := by
  let P := regionalIdleColumn (n:=n) i
  have h : ‖P‖*‖P‖=1 := by
    rw [←Matrix.l2_opNorm_conjTranspose_mul_self,regionalIdleColumn_adj_mul,norm_one]
  nlinarith [norm_nonneg P]

theorem exterior_regional_block_norm_le (X : Matrix (a×n) (a×n) ℂ) (i k : a) :
    ‖exteriorHeatBlock X i k‖≤‖X‖ := by
  let P := regionalIdleColumn (n:=n) i
  let T := regionalIdleColumn (n:=n) k
  have he : exteriorHeatBlock X i k=Pᴴ*(X*T) := by
    ext u v
    simp [exteriorHeatBlock,P,T,regionalIdleColumn,Matrix.mul_apply,
      Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_eq',
      Finset.sum_ite_eq,apply_ite (starRingEnd ℂ)]
  have hp : ‖Pᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact regionalIdleColumn_norm i
  have ht : ‖T‖≤1 := regionalIdleColumn_norm k
  rw [he]
  calc
    _ ≤ ‖Pᴴ‖ * ‖X*T‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (‖X‖*1) := by gcongr; exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
    _ = _ := by ring

theorem exterior_regional_tensor_norm_le (U : Matrix a a ℂ) (Y : Matrix n n ℂ) :
    ‖U⊗ₖY‖≤‖U‖*‖Y‖ := by
  let P := physicalIdleEmbedding (n:=a) (m:=n)
  let T := exteriorFirstIdleEmbedding (a:=a) (n:=n)
  have hu : ‖P U‖≤‖U‖ := NonUnitalStarAlgHom.norm_apply_le P U
  have hy : ‖T Y‖≤‖Y‖ := NonUnitalStarAlgHom.norm_apply_le T Y
  have he : U⊗ₖY=P U*T Y := by
    change U⊗ₖY=(U⊗ₖ(1:Matrix n n ℂ))*((1:Matrix a a ℂ)⊗ₖY)
    rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul hu hy (norm_nonneg _) (norm_nonneg _))

variable {v : Type*} [Fintype v] [DecidableEq v] [Nonempty v]

/-- Blockwise amplification of a map whose matrix input and output
registers can differ. The latter is the full ambient register in §5.7. -/
def exteriorRegionalRectAmplify (F : Matrix n n ℂ→L[ℂ]Matrix v v ℂ) :
    Matrix (a×n) (a×n) ℂ→L[ℂ]Matrix (a×v) (a×v) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X x y=>F (exteriorHeatBlock X x.1 y.1) x.2 y.2
    map_add' := by
      intro X Z
      ext x y
      change F (exteriorHeatBlock (X+Z) x.1 y.1) x.2 y.2 =
        F (exteriorHeatBlock X x.1 y.1) x.2 y.2+F (exteriorHeatBlock Z x.1 y.1) x.2 y.2
      rw [show exteriorHeatBlock (X+Z) x.1 y.1=exteriorHeatBlock X x.1 y.1+exteriorHeatBlock Z x.1 y.1 from rfl,
        map_add,Matrix.add_apply]
    map_smul' := by
      intro c X
      ext x y
      change F (exteriorHeatBlock (c • X) x.1 y.1) x.2 y.2 = c • F (exteriorHeatBlock X x.1 y.1) x.2 y.2
      rw [show exteriorHeatBlock (c • X) x.1 y.1=c • exteriorHeatBlock X x.1 y.1 from rfl,
        map_smul,Matrix.smul_apply] }

/-- The matrix-unit sum is over the input support, not the output
volume or the dimension of the idle reference. -/
theorem exterior_regional_rect_amplification_le
    (F : Matrix n n ℂ→L[ℂ]Matrix v v ℂ) :
    ‖exteriorRegionalRectAmplify (a:=a) F‖≤(Fintype.card n:ℝ)^2*‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  let S := regionalMatrixReindex (Equiv.prodComm a n)
  let Y (i k : n) := exteriorHeatBlock (S X) i k
  let P (i k : n) := Matrix.single i k (1:ℂ)
  have hy (i k : n) : ‖Y i k‖≤‖X‖ :=
    (exterior_regional_block_norm_le (S X) i k).trans_eq (norm_regionalMatrixReindex _ _)
  have hx (v w : a) : exteriorHeatBlock X v w =
      ∑ (i:n),∑ (k:n),(Y i k v w) • P i k := by
    ext r s
    simp [Y,S,P,regionalMatrixReindex,Matrix.reindexAlgEquiv,exteriorHeatBlock,
      Matrix.sum_apply,Matrix.single,Matrix.smul_apply,smul_eq_mul,mul_ite,ite_and,
      Finset.sum_ite_eq',Finset.sum_ite_eq]
  have he : exteriorRegionalRectAmplify F X =
      ∑ (i:n),∑ (k:n),(Y i k)⊗ₖ(F (P i k)) := by
    ext ⟨v,r⟩ ⟨w,s⟩
    change F (exteriorHeatBlock X v w) r s = _
    rw [hx v w]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.kronecker_apply]
  rw [he]
  calc
    _ ≤ ∑ (i:n),∑ (k:n),‖(Y i k)⊗ₖ(F (P i k))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _=>norm_sum_le _ _)
    _ ≤ ∑ (_i:n),∑ (_k:n),‖F‖*‖X‖ := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro k _
      have hp : ‖F (P i k)‖≤‖F‖ := (F.le_opNorm _).trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (interior_matrix_unit_norm_le i k) (norm_nonneg F))
      exact (exterior_regional_tensor_norm_le _ _).trans
        (by simpa only [mul_comm ‖X‖] using mul_le_mul (hy i k) hp (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Square version used for logarithmic-time smoothing. -/
theorem exterior_regional_idle_amplification_le
    (F : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) :
    ‖exteriorHeatAmplified (a:=a) F‖≤(Fintype.card n:ℝ)^2*‖F‖ :=
  exterior_regional_rect_amplification_le F

end TFIMCKG
