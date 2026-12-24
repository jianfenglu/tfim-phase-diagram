module
public import TFIMCKG.CompressedInformationProjection

/-! Section 4.2, (4.7), in literal tensor registers: every bipartite PSD
matrix is dominated by dim(B) I_B⊗Tr_B(ρ), without lower spectral
bounds. The proof keeps the exact ordinary partial trace. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Fintype o] [DecidableEq o]

omit [DecidableEq i] in
theorem gram_sum_le_card (P : i→Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (∑k,P k)ᴴ * X * (∑k,P k) ≤ (Fintype.card i:ℝ) • ∑k,(P k)ᴴ*X*P k := by
  let A (j k : i) := (P j)ᴴ*X*P k
  have hh (j k : i) : A j k+A k j≤A j j+A k k := by
    have hp := (hX.conjTranspose_mul_mul_same (P j-P k)).nonneg
    apply sub_nonneg.mp
    convert hp using 1
    simp only [A,Matrix.conjTranspose_sub,sub_mul,mul_sub];abel
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hh j k))
  have he : (∑j,∑k,A k j)=(∑j,∑k,A j k) := Finset.sum_comm
  have hg : (∑k,P k)ᴴ*X*(∑k,P k)=∑j,∑k,A j k := by
    simp only [A,Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum];exact Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,he] at hs
  rw [hg]
  apply (smul_le_smul_iff_of_pos_left (show 0<(2:ℝ) by norm_num)).mp
  rw [←Finset.smul_sum] at hs
  simpa only [Nat.cast_smul_eq_nsmul,two_smul,A] using hs

def exteriorPartialTrace (X : Matrix (i×o) (i×o) ℂ) : Matrix o o ℂ :=
  ∑k:i, X.submatrix (k,·) (k,·)

def exteriorUnit (j k : i) : Matrix (i×o) (i×o) ℂ :=
  physicalIdleEmbedding (Matrix.single j k (1:ℂ))

private theorem eUnitGram (X : Matrix (i×o) (i×o) ℂ) (j k : i) (u v : i) (a b : o) :
    (((exteriorUnit (o:=o) j k)ᴴ*X*exteriorUnit (o:=o) j k) : Matrix (i×o) (i×o) ℂ) (u,a) (v,b)=
      if u=k ∧ v=k then X (j,a) (j,b) else 0 := by
  classical
  have hU (z w : i) (c d : o) : exteriorUnit j k (z,c) (w,d) =
      (if z=j ∧ w=k ∧ c=d then (1:ℂ) else 0) := by
    change Matrix.single j k (1:ℂ) z w * (1:Matrix o o ℂ) c d=_
    simp only [Matrix.single,Matrix.of_apply,Matrix.one_apply]
    split_ifs <;> simp_all
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,hU]
  by_cases hu : u=k <;> by_cases hv : v=k <;> simp [hu,hv,eq_comm,Finset.sum_ite_irrel,ite_and,apply_ite (starRingEnd ℂ),ite_mul]

theorem exteriorGram_eq_partial (X : Matrix (i×o) (i×o) ℂ) :
    (∑j:i,∑k:i,(exteriorUnit (o:=o) j k)ᴴ*X*exteriorUnit j k)=(1:Matrix i i ℂ) ⊗ₖ exteriorPartialTrace X := by
  ext ⟨u,a⟩ ⟨v,b⟩
  simp only [Matrix.sum_apply,eUnitGram,Matrix.kronecker_apply,Matrix.one_apply,exteriorPartialTrace,
    Matrix.submatrix_apply]
  by_cases hu : u=v
  · subst v;simp
  · have hh k : ¬(u=k ∧ v=k) := by rintro ⟨rfl,rfl⟩;exact hu rfl
    simp [hu,hh]

theorem exterior_partial_trace_domination {X : Matrix (i×o) (i×o) ℂ} (hX : X.PosSemidef) :
    X≤(Fintype.card i:ℝ) • ((1:Matrix i i ℂ) ⊗ₖ exteriorPartialTrace X) := by
  have h1 : ∑k:i,exteriorUnit (o:=o) k k=1 := by
    simp only [exteriorUnit,←map_sum,Matrix.sum_single_one,map_one]
  have hh := gram_sum_le_card (fun k:i=>exteriorUnit (o:=o) k k) hX
  rw [h1,Matrix.conjTranspose_one,one_mul,mul_one] at hh
  apply hh.trans
  apply smul_le_smul_of_nonneg_left _ (by positivity : 0≤(Fintype.card i:ℝ))
  rw [←exteriorGram_eq_partial]
  apply Finset.sum_le_sum
  intro k _
  exact Finset.single_le_sum (fun j _=>(hX.conjTranspose_mul_mul_same (exteriorUnit k j)).nonneg) (Finset.mem_univ k)

end TFIMCKG
