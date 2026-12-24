module
public import TFIMCKG.EntropyFlowRotationCorrection
public import TFIMCKG.ExteriorDoubledHeatKraus
public import TFIMCKG.RegionalResidualProduct
/-! Identify the physical doubled filter in (5.5) with the exact
canonical Kraus lists used in the weighted-column estimates of §7. No
comparison of separately chosen Kraus lists or rank factor is involved. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder ComplexOrder

variable {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype q]
variable {Q : Matrix n n ℂ}

def entropyFlowSourcePartner (hQ : Q.IsHermitian) (o : Matrix n n ℂ) : Matrix n n ℂ :=
  bohrMultiplier hQ gaussianParentBohrTimeMultiplier o

def entropyFlowPhysicalHeat (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  let R := entropyGibbsFourthUnit Q hQ
  let e := (matrixSandwichEquiv R).toContinuousLinearEquiv
  e.toContinuousLinearMap.comp (Φ.comp e.symm.toContinuousLinearMap)

theorem entropyFlowPhysicalHeat_on_sandwich (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ) :
    let R := gibbsFourthRoot Q hQ
    entropyFlowPhysicalHeat hQ Φ (R*X*R)=R*(Φ X)*R := by
  intro R
  let S := entropyGibbsFourthUnit Q hQ
  let e := (matrixSandwichEquiv S).toContinuousLinearEquiv
  have hS : (S:Matrix n n ℂ)=R := entropyGibbsFourthUnit_val Q hQ
  have he (A : Matrix n n ℂ) : e A=R*A*R := by
    change matrixSandwichEquiv S A=_
    rw [matrixSandwichEquiv_apply,hS]
  change e (Φ (e.symm (R*X*R)))=_
  rw [←he X,e.symm_apply_apply,he]

theorem entropyFlowPhysicalHeat_fixed (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (hΦ : Φ 1=1) :
    entropyFlowPhysicalHeat hQ Φ (gibbsSqrt Q hQ)=gibbsSqrt Q hQ := by
  rw [←gibbsFourthRoot_mul_self Q hQ]
  simpa only [hΦ,mul_one] using entropyFlowPhysicalHeat_on_sandwich hQ Φ (1:Matrix n n ℂ)

theorem entropyFlowPhysicalHeat_eq_Kraus (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    {κ : Type*} [Fintype κ] (Γ : κ→Matrix n n ℂ)
    (hΓ : ∀ Y,Φ Y=entropyKrausChannel Γ Y) (Y : Matrix n n ℂ) :
    entropyFlowPhysicalHeat hQ Φ Y =
      entropyKrausHSTransfer (entropyGibbsFourthUnit Q hQ) Γ Y := by
  let R := entropyGibbsFourthUnit Q hQ
  change matrixSandwichEquiv R (Φ ((matrixSandwichEquiv R).symm Y))=
    (R:Matrix n n ℂ)*entropyKrausChannel Γ ((↑R⁻¹:Matrix n n ℂ)*Y*(↑R⁻¹:Matrix n n ℂ))*(R:Matrix n n ℂ)
  rw [exterior_sandwich_inv,hΓ,matrixSandwichEquiv_apply]

theorem entropyFlowPhysicalHeat_eq_doubled (hQ : Q.IsHermitian)
    (p : q→Matrix n n ℂ) (hp : ∀ x,(p x).IsHermitian)
    (t : ℝ) (ht : 0≤t) (Y : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    entropyFlowPhysicalHeat hQ Φ.toContinuousLinearMap Y =
      exp (t • exteriorDoubledHeatGenerator hQ p) Y := by
  intro Φ
  rw [exterior_doubled_heat_conjugacy]
  rfl

def entropyFlowRegionalStep (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (o Y : Matrix n n ℂ) : Matrix n n ℂ :=
  let P := entropyFlowPhysicalHeat hQ Φ
  let m := entropyFlowSourcePartner hQ o
  P (entropyTransportMultiplier m Y)-entropyTransportMultiplier m (P Y)

theorem entropyFlowSourcePartner_on_root (hQ : Q.IsHermitian) (o : Matrix n n ℂ) :
    let R := gibbsFourthRoot Q hQ
    entropyTransportMultiplier (entropyFlowSourcePartner hQ o) (gibbsSqrt Q hQ) =
      (1/2:ℂ) • (R*o*R) := by
  intro R
  let B := bohrMultiplier hQ (fun x=>(Real.tanh (x/4):ℂ)) o
  let m := entropyFlowSourcePartner hQ o
  have hL : m*R=R*((1/2:ℂ) • (o+B)) := (gaussian_left_loss_fourthRoot hQ o).symm
  have hR : R*m=((1/2:ℂ) • (o-B))*R := (gaussian_right_loss_fourthRoot hQ o).symm
  unfold entropyTransportMultiplier
  change (1/2:ℂ) • (m*gibbsSqrt Q hQ+gibbsSqrt Q hQ*m)=_
  rw [←gibbsFourthRoot_mul_self Q hQ,show gibbsFourthRoot Q hQ=R from rfl,
    ←mul_assoc m R R,hL]
  have h : (R*R)*m=R*(((1/2:ℂ) • (o-B))*R) := by
    rw [mul_assoc,hR]
  rw [h]
  congr 1
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul,←mul_assoc]
  module

/-- Apply a single *physical* commutator in the entropy generator to Ω.
The first term is its actual Gibbs-preserving regional channel. -/
theorem entropyFlowRegionalStep_on_root (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (hΦ : Φ 1=1) (o : Matrix n n ℂ) :
    let R := gibbsFourthRoot Q hQ
    entropyFlowRegionalStep hQ Φ o (gibbsSqrt Q hQ) =
      (1/2:ℂ) • (R*(Φ o-o)*R) := by
  intro R
  unfold entropyFlowRegionalStep
  dsimp only
  rw [entropyFlowSourcePartner_on_root,entropyFlowPhysicalHeat_fixed hQ Φ hΦ,
    entropyFlowSourcePartner_on_root,map_smul,entropyFlowPhysicalHeat_on_sandwich]
  simp only [Matrix.mul_sub,Matrix.sub_mul,smul_sub]
  rfl

/-- Pair identity on arbitrary trial matrices, using exactly the same
canonical H/C lists already used in the physical §7.2 column estimates. -/
theorem entropyFlowRegionalStep_actual_pairs (hQ : Q.IsHermitian)
    (p : q→Matrix n n ℂ) (hp : ∀ x,(p x).IsHermitian)
    (t : ℝ) (ht : 0≤t) (o Y : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let H := entropyHermitianKrausList (entropyGibbsFourthUnit Q hQ) Γ
    let m := entropyFlowSourcePartner hQ o
    entropyFlowRegionalStep hQ Φ.toContinuousLinearMap o Y =
      ∑ a, (H a*Y*entropyTransportPartner m (H a)-entropyTransportPartner m (H a)*Y*H a) := by
  intro Φ Γ H m
  have hΓ : ∀ Z,Φ Z=entropyKrausChannel Γ Z :=
    (entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)).1
  change entropyFlowPhysicalHeat hQ Φ.toContinuousLinearMap (entropyTransportMultiplier m Y)-
      entropyTransportMultiplier m (entropyFlowPhysicalHeat hQ Φ.toContinuousLinearMap Y)=_
  rw [entropyFlowPhysicalHeat_eq_Kraus hQ Φ.toContinuousLinearMap Γ hΓ,
    entropyFlowPhysicalHeat_eq_Kraus hQ Φ.toContinuousLinearMap Γ hΓ]
  exact gaussianRegionalSemigroup_commutator_eq_sum_pairs hQ p hp t ht m Y

end TFIMCKG
