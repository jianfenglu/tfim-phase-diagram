module
public import TFIMCKG.ExteriorRegionalIdleSmoothing
public import TFIMCKG.RegionalCompressedExterior
import all TFIMCKG.TraceMixing

/-! The physical cut semigroup acts on the original ambient space as
the compressed active cut with *all* omitted spins and the actual
reference treated as a single idle system. All constants above depend
only on the compressed active factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {s a : Type*} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a] [Nonempty a]

def exteriorRegionalAmbientCutRegroup (D : Finset s) :
    (SpinConfig D×(SpinConfig (SpinOutside D)×a)) ≃ (SpinConfig s×a) where
  toFun x := ((spinRegisterSplit D).symm (x.1,x.2.1),x.2.2)
  invFun y := ((spinRegisterSplit D y.1).1,((spinRegisterSplit D y.1).2,y.2))
  left_inv := by rintro ⟨x,y,z⟩;simp
  right_inv := by rintro ⟨x,z⟩; simp

theorem exterior_regional_ambient_cut_regroup (D : Finset s) (Y : SpinCutMatrix D) :
    regionalMatrixReindex (exteriorRegionalAmbientCutRegroup (a:=a) D)
      (physicalIdleEmbedding (m:=SpinConfig (SpinOutside D)×a) Y)=
    physicalIdleEmbedding (m:=a) (spinInteriorStarEmbedding D Y) := by
  ext ⟨x,u⟩ ⟨z,v⟩
  change Y ((spinRegisterSplit D x).1) ((spinRegisterSplit D z).1)*
    (1:Matrix (SpinConfig (SpinOutside D)×a) (SpinConfig (SpinOutside D)×a) ℂ)
      ((spinRegisterSplit D x).2,u) ((spinRegisterSplit D z).2,v)=
    (Y ((spinRegisterSplit D x).1) ((spinRegisterSplit D z).1)*
      (1:SpinCutMatrix (SpinOutside D)) ((spinRegisterSplit D x).2) ((spinRegisterSplit D z).2))*
      (1:Matrix a a ℂ) u v
  rw [←Matrix.one_kronecker_one,Matrix.kronecker_apply,mul_assoc]

universe uIdle

theorem exterior_regional_absorption_transfer {A : Type*} [NormedRing A]
    (F G Fcut Gcut : A) (bF bG bcut : ℝ)
    (hF : ‖F‖≤1) (hGc : ‖Gcut‖≤1)
    (hA : ‖F-Fcut‖≤bF) (hB : ‖G-Gcut‖≤bG) (hcut : ‖Gcut*Fcut-Gcut‖≤bcut) :
    ‖G*F-G‖≤bcut+bF+2*bG := by
  have hEq : G*F-G=(((G-Gcut)*F+Gcut*(F-Fcut))+(Gcut*Fcut-Gcut))+(Gcut-G) := by
    noncomm_ring
  rw [hEq]
  have h₁ : ‖(G-Gcut)*F‖≤bG := (norm_mul_le _ _).trans (by
    simpa only [mul_one] using mul_le_mul hB hF (norm_nonneg _) ((norm_nonneg _).trans hB))
  have h₂ : ‖Gcut*(F-Fcut)‖≤bF := (norm_mul_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul hGc hA (norm_nonneg _) zero_le_one)
  have h₃ : ‖Gcut-G‖≤bG := by rw [norm_sub_rev];exact hB
  calc
    _ ≤ ‖(G-Gcut)*F‖+‖Gcut*(F-Fcut)‖+‖Gcut*Fcut-Gcut‖+‖Gcut-G‖ :=
      (norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)
    _ ≤ bG+bF+bcut+bG := add_le_add (add_le_add (add_le_add h₁ h₂) hcut) h₃
    _ = _ := by ring

theorem exterior_regional_ambient_cut_evolution (D : Finset s) {Q : SpinCutMatrix D}
    (hQ : Q.IsHermitian) {j : Type*} [Fintype j] (p : j→SpinCutMatrix D)
    (hp : ∀i,(p i).IsHermitian) (t : ℝ) :
    let M := physicalIdleEmbedding (n:=SpinConfig s) (m:=a)
    let E := spinInteriorStarEmbedding D
    let A := regionalMatrixReindex (exteriorRegionalAmbientCutRegroup (a:=a) D)
    let P := exteriorRegionalIdleGenerator (a:=SpinConfig (SpinOutside D)×a) hQ p
    let G := (gaussianHeisenbergLinearMap (physicalEmbedding_hermitian M (physicalEmbedding_hermitian E hQ))
      (fun i=>M (E (p i)))).toContinuousLinearMap
    ∀ X,A (NormedSpace.exp (t • P) X)=NormedSpace.exp (t • G) (A X) := by
  intro M E A P G
  let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=SpinConfig (SpinOutside D)×a)
  let hR := physicalEmbedding_hermitian J hQ
  let hG := physicalEmbedding_hermitian M (physicalEmbedding_hermitian E hQ)
  have hj (V : SpinCutMatrix D) : A (J V)=M (E V) := exterior_regional_ambient_cut_regroup D V
  have hI (Y : Matrix (SpinConfig D×(SpinConfig (SpinOutside D)×a))
      (SpinConfig D×(SpinConfig (SpinOutside D)×a)) ℂ) : A (P Y)=G (A Y) := by
    change A (gaussianHeisenbergLinearMap hR (fun i=>J (p i)) Y)=
      gaussianHeisenbergLinearMap hG (fun i=>M (E (p i))) (A Y)
    rw [gaussianHeisenbergLinearMap_apply hR _ (fun i=>physicalEmbedding_hermitian J (hp i)),
      gaussianHeisenbergLinearMap_apply hG _ (fun i=>physicalEmbedding_hermitian M (physicalEmbedding_hermitian E (hp i)))]
    change A.toStarAlgHom (gaussianHeisenberg hR (fun i=>J (p i)) Y)=_
    rw [physicalEmbedding_gaussianHeisenberg A.toStarAlgHom A.injective hR _ (fun i=>physicalEmbedding_hermitian J (hp i))]
    have hh (U V : Matrix (SpinConfig s×a) (SpinConfig s×a) ℂ) (hU : U.IsHermitian) (hV : V.IsHermitian)
        (h : U=V) : gaussianHeisenberg hU (fun i=>M (E (p i))) (A Y)=
        gaussianHeisenberg hV (fun i=>M (E (p i))) (A Y) := by subst V; rfl
    simp only [show ∀ Z : SpinCutMatrix D,A.toStarAlgHom (J Z)=M (E Z) from hj]
    exact hh _ _ _ _ (hj Q)
  have hIT (Y : Matrix (SpinConfig D×(SpinConfig (SpinOutside D)×a))
      (SpinConfig D×(SpinConfig (SpinOutside D)×a)) ℂ) : A ((t • P) Y)=(t • G) (A Y) := by
    change A (t • P Y)=t • G (A Y)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,hI]
    rfl
  exact fun X=>endExp_intertwine _ _ A.toStarAlgHom.toAlgHom.toLinearMap.toContinuousLinearMap hIT X

end TFIMCKG
