module
public import TFIMCKG.ExteriorAmplifiedHeat
public import TFIMCKG.ExteriorPositiveParts

/-! The off-diagonal two-by-two embedding transports the absolute-value
energy inequality to both singular square roots of a Hilbert–Schmidt input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra BigOperators

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

def exteriorBlockMatrix (A : Bool→Bool→Matrix n n ℂ) : Matrix (Bool×n) (Bool×n) ℂ :=
  fun i j=>A i.1 j.1 i.2 j.2

def exteriorBlockDiagonal (A B : Matrix n n ℂ) : Matrix (Bool×n) (Bool×n) ℂ :=
  exteriorBlockMatrix (fun i j=> if i=j then if i then B else A else 0)

def exteriorOffDiagonal (A : Matrix n n ℂ) : Matrix (Bool×n) (Bool×n) ℂ :=
  exteriorBlockMatrix (fun i j=> if i=j then 0 else if i then Aᴴ else A)

theorem exterior_block_ext {A B : Matrix (Bool×n) (Bool×n) ℂ}
    (h : ∀ i j : Bool, exteriorHeatBlock A i j=exteriorHeatBlock B i j) : A=B := by
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrArg (fun X : Matrix n n ℂ=>X u v) (h i j)

@[simp] theorem exteriorBlockMatrix_block (A : Bool→Bool→Matrix n n ℂ) (i j : Bool) :
    exteriorHeatBlock (exteriorBlockMatrix A) i j=A i j := rfl

@[simp] theorem exteriorBlockDiagonal_block (A B : Matrix n n ℂ) (i j : Bool) :
    exteriorHeatBlock (exteriorBlockDiagonal A B) i j=(if i=j then if i then B else A else 0) := rfl

@[simp] theorem exteriorOffDiagonal_block (A : Matrix n n ℂ) (i j : Bool) :
    exteriorHeatBlock (exteriorOffDiagonal A) i j=(if i=j then 0 else if i then Aᴴ else A) := rfl

theorem exterior_heat_block_mul (A B : Matrix (Bool×n) (Bool×n) ℂ) (i j : Bool) :
    exteriorHeatBlock (A*B) i j =
      exteriorHeatBlock A i false*exteriorHeatBlock B false j+
      exteriorHeatBlock A i true*exteriorHeatBlock B true j := by
  ext u v
  simp only [exteriorHeatBlock,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.add_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm _ _

theorem exterior_heat_block_conjTranspose (A : Matrix (Bool×n) (Bool×n) ℂ) (i j : Bool) :
    exteriorHeatBlock (Aᴴ) i j=(exteriorHeatBlock A j i)ᴴ := rfl

theorem exterior_heat_block_neg (A : Matrix (Bool×n) (Bool×n) ℂ) (i j : Bool) :
    exteriorHeatBlock (-A) i j=-(exteriorHeatBlock A i j) := rfl

theorem exterior_heat_block_trace (A : Matrix (Bool×n) (Bool×n) ℂ) :
    A.trace=(exteriorHeatBlock A false false).trace+(exteriorHeatBlock A true true).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fintype.sum_bool,exteriorHeatBlock,Matrix.submatrix_apply]
  exact add_comm _ _

theorem exterior_blockdiag_mul (A B C D : Matrix n n ℂ) :
    exteriorBlockDiagonal A B*exteriorBlockDiagonal C D=exteriorBlockDiagonal (A*C) (B*D) := by
  apply exterior_block_ext
  intro i j
  rw [exterior_heat_block_mul]
  cases i <;> cases j <;> simp

theorem exterior_blockdiag_hermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (exteriorBlockDiagonal A B).IsHermitian := by
  apply exterior_block_ext
  intro i j
  rw [exterior_heat_block_conjTranspose]
  cases i <;> cases j <;> simp [hA.eq,hB.eq]

theorem exterior_offdiag_hermitian (A : Matrix n n ℂ) :
    (exteriorOffDiagonal A).IsHermitian := by
  apply exterior_block_ext
  intro i j
  rw [exterior_heat_block_conjTranspose]
  cases i <;> cases j <;> simp

theorem exterior_offdiag_sq (A : Matrix n n ℂ) :
    exteriorOffDiagonal A*exteriorOffDiagonal A=exteriorBlockDiagonal (A*Aᴴ) (Aᴴ*A) := by
  apply exterior_block_ext
  intro i j
  rw [exterior_heat_block_mul]
  cases i <;> cases j <;> simp

theorem exterior_blockdiag_psd {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (exteriorBlockDiagonal A B).PosSemidef := by
  let R := exteriorBlockDiagonal (CFC.sqrt A) (CFC.sqrt B)
  have hh : R.IsHermitian := exterior_blockdiag_hermitian
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have he : Rᴴ*R=exteriorBlockDiagonal A B := by
    rw [hh.eq]
    unfold R
    rw [exterior_blockdiag_mul,CFC.sqrt_mul_sqrt_self _ hA.nonneg,CFC.sqrt_mul_sqrt_self _ hB.nonneg]
  exact he ▸ Matrix.posSemidef_conjTranspose_mul_self R

theorem exterior_blockdiag_sqrt {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (exteriorBlockDiagonal A B)=exteriorBlockDiagonal (CFC.sqrt A) (CFC.sqrt B) := by
  apply CFC.sqrt_unique
  · rw [exterior_blockdiag_mul,CFC.sqrt_mul_sqrt_self _ hA.nonneg,CFC.sqrt_mul_sqrt_self _ hB.nonneg]
  · have hAs : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hBs : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    exact (exterior_blockdiag_psd hAs hBs).nonneg

theorem exterior_amplified_energy_blocks (G : Matrix n n ℂ→L[ℂ]Matrix n n ℂ)
    (Y : Matrix (Bool×n) (Bool×n) ℂ) :
    exteriorGeneratorEnergy (exteriorHeatAmplified G) Y =
      exteriorGeneratorEnergy G (exteriorHeatBlock Y false false)+
      exteriorGeneratorEnergy G (exteriorHeatBlock Y true false)+
      exteriorGeneratorEnergy G (exteriorHeatBlock Y false true)+
      exteriorGeneratorEnergy G (exteriorHeatBlock Y true true) := by
  unfold exteriorGeneratorEnergy
  rw [exterior_heat_block_trace,exterior_heat_block_mul,exterior_heat_block_mul]
  simp only [exterior_heat_block_conjTranspose,exterior_heat_block_neg,exteriorHeatAmplified_block,
    Matrix.trace_add,Complex.add_re]
  ring

theorem exterior_energy_selfAdjoint_absolute (G : Matrix n n ℂ→L[ℂ]Matrix n n ℂ)
    (hpos : ∀ t : ℝ,0≤t → ∀ X : Matrix n n ℂ, X.PosSemidef →
      (NormedSpace.exp (t • G) X).PosSemidef)
    (Y : Matrix n n ℂ) (hY : Y.IsHermitian) :
    exteriorGeneratorEnergy G (CFC.sqrt (Y*Y))≤exteriorGeneratorEnergy G Y := by
  let P := Y⁺
  let N := Y⁻
  have hP := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg Y)
  have hN := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg Y)
  have hP' : P.IsHermitian := hP.isHermitian
  have hN' : N.IsHermitian := hN.isHermitian
  have hsub : P-N=Y := CFC.posPart_sub_negPart Y hY
  have hPN : P*N=0 := CFC.posPart_mul_negPart Y
  have hNP : N*P=0 := CFC.negPart_mul_posPart Y
  have hroot : P+N=CFC.sqrt (Y*Y) := by
    symm
    refine CFC.sqrt_unique (a:=Y*Y) (b:=P+N) ?_ (add_nonneg hP.nonneg hN.nonneg)
    calc
      _ = (P-N)*(P-N) := by
        simp only [add_mul,mul_add,sub_mul,mul_sub,hPN,hNP,add_zero,zero_add,sub_zero,zero_sub,sub_neg_eq_add]
      _ = Y*Y := congrArg₂ (· * ·) hsub hsub
  have hc := exterior_heat_positive_parts_energy G hpos P N hP hN hPN
  rw [hsub] at hc
  rw [←hroot]
  refine le_trans ?_ hc
  have hcross₁ := exterior_heat_cross_nonnegative G hpos P N hP hN hPN
  have hcross₂ := exterior_heat_cross_nonnegative G hpos N P hN hP hNP
  unfold exteriorGeneratorEnergy
  simp only [Matrix.conjTranspose_add,hP'.eq,hN'.eq,map_add,neg_add_rev,add_mul,mul_add,mul_neg,
    Matrix.trace_add,Matrix.trace_neg,Complex.add_re,Complex.neg_re]
  linarith only [hcross₁,hcross₂]

theorem exterior_doubled_energy_adjoint {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (Y : Matrix n n ℂ) :
    exteriorGeneratorEnergy (exteriorDoubledHeatGenerator hQ p) Yᴴ =
      exteriorGeneratorEnergy (exteriorDoubledHeatGenerator hQ p) Y := by
  unfold exteriorGeneratorEnergy
  rw [Matrix.conjTranspose_conjTranspose,←exterior_doubled_generator_star hQ p hp,
    ←Matrix.conjTranspose_neg,Matrix.trace_mul_comm Y]
  let A := -(exteriorDoubledHeatGenerator hQ p Y)
  change (Aᴴ*Y).trace.re=(Yᴴ*A).trace.re
  rw [←Matrix.conjTranspose_conjTranspose Y,←Matrix.conjTranspose_mul,Matrix.trace_conjTranspose]
  simp

theorem exterior_gaussian_both_absolute_energies {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀ j,(p j).IsHermitian) (Y : Matrix n n ℂ) :
    gaussianParentForm Q p (CFC.sqrt (Y*Yᴴ))+
      gaussianParentForm Q p (CFC.sqrt (Yᴴ*Y))≤2*gaussianParentForm Q p Y := by
  let G := exteriorDoubledHeatGenerator hQ p
  have h := exterior_energy_selfAdjoint_absolute (exteriorHeatAmplified (a:=Bool) G)
    (exterior_doubled_heat_amplified_positive hQ p hp) (exteriorOffDiagonal Y) (exterior_offdiag_hermitian Y)
  rw [exterior_offdiag_sq,
    exterior_blockdiag_sqrt (Matrix.posSemidef_self_mul_conjTranspose Y)
      (Matrix.posSemidef_conjTranspose_mul_self Y),
    exterior_amplified_energy_blocks,exterior_amplified_energy_blocks] at h
  simp only [exteriorBlockDiagonal_block,exteriorOffDiagonal_block,Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false,
    show exteriorGeneratorEnergy G (0:Matrix n n ℂ)=0 by simp [exteriorGeneratorEnergy],
    zero_add,add_zero,show exteriorGeneratorEnergy G Yᴴ=exteriorGeneratorEnergy G Y from
      exterior_doubled_energy_adjoint hQ p hp Y] at h
  have he (V : Matrix n n ℂ) : exteriorGeneratorEnergy G V=gaussianParentForm Q p V :=
    (gaussianParentForm_eq_neg_doubledGenerator hQ p hp V).symm
  simp only [he] at h
  rw [two_mul]
  exact h

end TFIMCKG
