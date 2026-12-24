module
public import TFIMCKG.RegionalSemigroupCP

/-! Complete positivity of the actual Hilbert–Schmidt heat semigroup
in its positive-quarter-root coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra BigOperators

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

def exteriorDoubledHeatGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  (gaussianDoubledGenerator hQ p).toContinuousLinearMap

theorem exterior_sandwich_inv (U : (Matrix n n ℂ)ˣ) (Y : Matrix n n ℂ) :
    (matrixSandwichEquiv U).symm Y=(↑(U⁻¹):Matrix n n ℂ)*Y*(↑(U⁻¹):Matrix n n ℂ) := by
  change (↑(U⁻¹):Matrix n n ℂ)*(Y*(↑(U⁻¹):Matrix n n ℂ))=_
  rw [mul_assoc]

theorem exterior_inverse_hermitian (U : (Matrix n n ℂ)ˣ)
    (hU : (↑U:Matrix n n ℂ).IsHermitian) : (↑(U⁻¹):Matrix n n ℂ).IsHermitian := by
  let W : Matrix n n ℂ := ↑(U⁻¹)
  let R : Matrix n n ℂ := ↑U
  have h₁ : R*W=1 := U.val_inv
  have h₂ : Wᴴ*R=1 := by
    have H := congrArg Matrix.conjTranspose h₁
    rwa [Matrix.conjTranspose_mul,hU.eq,Matrix.conjTranspose_one] at H
  change Wᴴ=W
  calc
    Wᴴ = Wᴴ*(R*W) := by rw [h₁,mul_one]
    _ = W := by rw [←mul_assoc,h₂,one_mul]

theorem exterior_doubled_heat_conjugacy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (t : ℝ) (Y : Matrix n n ℂ) :
    NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Y =
      kmsSandwichEquiv Q hQ
        (NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)
          ((kmsSandwichEquiv Q hQ).symm Y)) := by
  let e := (kmsSandwichEquiv Q hQ).toContinuousLinearEquiv
  let D := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let C := e.conjContinuousAlgEquiv
  have hc : Continuous C := C.toLinearMap.continuous_of_finiteDimensional
  have h : exteriorDoubledHeatGenerator hQ p = C D := by
    ext Z
    rfl
  have ht : t • exteriorDoubledHeatGenerator hQ p = C (t • D) := by
    rw [h]
    change (t:ℂ) • C D = C ((t:ℂ) • D)
    rw [map_smul]
  rw [ht]
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  have he := NormedSpace.map_exp C.toAlgHom hc (t • D)
  change C (NormedSpace.exp (t • D))=NormedSpace.exp (C (t • D)) at he
  rw [←he]
  rfl

theorem exterior_doubled_heat_has_kraus {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (t : ℝ) (ht : 0≤t) :
    ∃ K : n×n→Matrix n n ℂ,∀Y : Matrix n n ℂ,
      NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Y=∑ j,(K j)ᴴ*Y*K j := by
  let U := (gibbsFourthRoot_posDef Q hQ).isUnit.unit
  let R : Matrix n n ℂ := U
  let W : Matrix n n ℂ := ↑(U⁻¹)
  have hR : R.IsHermitian := by
    change ((gibbsFourthRoot_posDef Q hQ).isUnit.unit:Matrix n n ℂ).IsHermitian
    rw [IsUnit.unit_spec]
    exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have hW : W.IsHermitian := exterior_inverse_hermitian U hR
  let S := NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)
  have hs : (entropyChoi S.toLinearMap).PosSemidef :=
    gaussianRegionalSemigroup_choi_posSemidef hQ p hp _ ht
  obtain ⟨K,hK⟩ := entropyChoi_posSemidef_yields_kraus S.toLinearMap hs
  refine ⟨fun j=>W*K j*R,?_⟩
  intro Y
  rw [exterior_doubled_heat_conjugacy hQ p t]
  change matrixSandwichEquiv U (S.toLinearMap ((matrixSandwichEquiv U).symm Y))=_
  rw [hK,exterior_sandwich_inv,matrixSandwichEquiv_apply]
  unfold entropyKrausChannel
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,hR.eq,hW.eq]
  apply Finset.sum_congr rfl
  intro j _
  noncomm_ring

theorem exterior_doubled_heat_positive {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (t : ℝ) (ht : 0≤t)
    (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) X).PosSemidef := by
  obtain ⟨K,hK⟩ := exterior_doubled_heat_has_kraus hQ p hp t ht
  rw [hK]
  apply Matrix.posSemidef_sum
  exact fun j _ => by simpa only [mul_assoc] using hX.conjTranspose_mul_mul_same (K j)

end TFIMCKG
