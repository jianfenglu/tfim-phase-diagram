module
public import TFIMCKG.ExteriorDoubledHeatKraus

/-! Exact amplification of the actual doubled CKG heat semigroup by an
idle finite register. All Kraus matrices are lifted as I (otimes K). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators

variable {n a ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Fintype ι]

def exteriorHeatBlock (X : Matrix (a×n) (a×n) ℂ) (i j : a) : Matrix n n ℂ :=
  X.submatrix (i,·) (j,·)

def exteriorHeatAmplified (F : Matrix n n ℂ→L[ℂ] Matrix n n ℂ) :
    Matrix (a×n) (a×n) ℂ →L[ℂ] Matrix (a×n) (a×n) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X x y => F (exteriorHeatBlock X x.1 y.1) x.2 y.2
    map_add' := by
      intro X Z
      ext x y
      change F (exteriorHeatBlock (X+Z) x.1 y.1) x.2 y.2 =
        F (exteriorHeatBlock X x.1 y.1) x.2 y.2 + F (exteriorHeatBlock Z x.1 y.1) x.2 y.2
      rw [show exteriorHeatBlock (X+Z) x.1 y.1=exteriorHeatBlock X x.1 y.1+exteriorHeatBlock Z x.1 y.1 from rfl,
        map_add,Matrix.add_apply]
    map_smul' := by
      intro c X
      ext x y
      change F (exteriorHeatBlock (c • X) x.1 y.1) x.2 y.2 = c • F (exteriorHeatBlock X x.1 y.1) x.2 y.2
      rw [show exteriorHeatBlock (c • X) x.1 y.1=c • exteriorHeatBlock X x.1 y.1 from rfl,
        map_smul,Matrix.smul_apply] }

@[simp] theorem exteriorHeatAmplified_block (F : Matrix n n ℂ→L[ℂ] Matrix n n ℂ)
    (X : Matrix (a×n) (a×n) ℂ) (i j : a) :
    exteriorHeatBlock (exteriorHeatAmplified F X) i j=F (exteriorHeatBlock X i j) := rfl

def exteriorHeatAmplificationHom :
    (Matrix n n ℂ→L[ℂ] Matrix n n ℂ)→ₐ[ℂ](Matrix (a×n) (a×n) ℂ→L[ℂ] Matrix (a×n) (a×n) ℂ) where
  toFun := exteriorHeatAmplified
  map_zero' := by ext X x y; rfl
  map_one' := by ext X x y; rfl
  map_add' := by intro F G; ext X x y; rfl
  map_mul' := by intro F G; ext X x y; rfl
  commutes' := by intro c; ext X x y; rfl

theorem exteriorHeatAmplified_exp_smul (G : Matrix n n ℂ→L[ℂ] Matrix n n ℂ) (t : ℝ) :
    exteriorHeatAmplified (a:=a) (NormedSpace.exp (t • G))=
      NormedSpace.exp (t • exteriorHeatAmplified (a:=a) G) := by
  let S := Matrix n n ℂ→L[ℂ] Matrix n n ℂ
  let T := Matrix (a×n) (a×n) ℂ→L[ℂ] Matrix (a×n) (a×n) ℂ
  let +nondep : NormedAlgebra ℚ S := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ T := .restrictScalars ℚ ℂ _
  let A : S→ₐ[ℂ]T := exteriorHeatAmplificationHom
  have hA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp A hA (t • G)
  have hs : A (t • G)=t • A G := by
    change A ((t:ℂ) • G)=(t:ℂ) • A G
    rw [map_smul]
  rw [hs] at h
  exact h

theorem exteriorHeatBlock_kronecker_left (X : Matrix (a×n) (a×n) ℂ) (K : Matrix n n ℂ)
    (i j : a) :
    exteriorHeatBlock (((1:Matrix a a ℂ)⊗ₖK)*X) i j =
      K*exteriorHeatBlock X i j := by
  classical
  ext u v
  simp only [exteriorHeatBlock,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem exteriorHeatBlock_kronecker_right (X : Matrix (a×n) (a×n) ℂ) (K : Matrix n n ℂ)
    (i j : a) :
    exteriorHeatBlock (X*((1:Matrix a a ℂ)⊗ₖK)) i j =
      exteriorHeatBlock X i j*K := by
  classical
  ext u v
  simp only [exteriorHeatBlock,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem exteriorHeatBlock_kronecker_kraus (X : Matrix (a×n) (a×n) ℂ) (K : Matrix n n ℂ)
    (i j : a) :
    exteriorHeatBlock (((1:Matrix a a ℂ)⊗ₖK)ᴴ * X * ((1:Matrix a a ℂ)⊗ₖK)) i j =
      Kᴴ*exteriorHeatBlock X i j*K := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    exteriorHeatBlock_kronecker_right,exteriorHeatBlock_kronecker_left]

theorem exteriorHeatAmplified_kraus {k : Type*} [Fintype k]
    (F : Matrix n n ℂ→L[ℂ] Matrix n n ℂ) (K : k→Matrix n n ℂ)
    (hK : ∀Y, F Y=∑ j,(K j)ᴴ*Y*K j) (X : Matrix (a×n) (a×n) ℂ) :
    exteriorHeatAmplified F X =
      ∑ j,((1:Matrix a a ℂ)⊗ₖK j)ᴴ*X*((1:Matrix a a ℂ)⊗ₖK j) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change F (exteriorHeatBlock X i j) u v=_
  rw [hK]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact (congrArg (fun A : Matrix n n ℂ=>A u v) (exteriorHeatBlock_kronecker_kraus X (K l) i j)).symm

theorem exterior_doubled_heat_amplified_positive {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀ j,(p j).IsHermitian) (t : ℝ) (ht : 0≤t)
    (X : Matrix (a×n) (a×n) ℂ) (hX : X.PosSemidef) :
    (NormedSpace.exp (t • exteriorHeatAmplified (exteriorDoubledHeatGenerator hQ p)) X).PosSemidef := by
  obtain ⟨K,hK⟩ := exterior_doubled_heat_has_kraus hQ p hp t ht
  rw [←exteriorHeatAmplified_exp_smul,exteriorHeatAmplified_kraus _ K hK]
  exact Matrix.posSemidef_sum _ fun j _ => by
    simpa only [mul_assoc] using hX.conjTranspose_mul_mul_same ((1:Matrix a a ℂ)⊗ₖK j)

end TFIMCKG
