module
public import TFIMCKG.ExteriorRegionalCutLPPLExpectation
public import TFIMCKG.ExteriorRegionalIdleSmoothing
import all TFIMCKG.TraceMixing

/-! In the unamplified scalar argument of Prop. 5.7 the only idle
system is literally the omitted spins. Thus the optimizer lift is a
bijection of the actual physical register, not a new model. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ}

theorem exterior_regional_plain_cut_evolution (b : Boundary) (K g : ℝ)
    (B D : Finset (Site L)) (hBD : B⊆D) (t : ℝ) :
    let A := exteriorRegisterReindex (spinRegisterSplit D).symm
    let hQ := regionalCompressedHamiltonian_hermitian b K g D
    let p (i : B×Fin 3) := regionalCompressedPauli D i.1.1 (hBD i.1.2) i.2
    let P := exteriorRegionalIdleGenerator (a:=SpinConfig (SpinOutside D)) hQ p
    let G := (gaussianHeisenbergLinearMap (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
      (exteriorTFIMRegionalProposal L B)).toContinuousLinearMap
    ∀ X,A (NormedSpace.exp (t • P) X)=NormedSpace.exp (t • G) (A X) := by
  intro A hQ p P G
  let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=SpinConfig (SpinOutside D))
  let R := regionalCompressedHamiltonian b K g D
  let hR := physicalEmbedding_hermitian J hQ
  let hG := isHermitian_spinInteriorHamiltonian (bonds L b) D K g
  have hRq : A (J R)=spinInteriorHamiltonian (bonds L b) D K g := regionalCompressedHamiltonian_embed b K g D
  have hp (i : B×Fin 3) : (p i).IsHermitian := regionalCompressedPauli_hermitian D _ _ _
  have hGq : (fun i=>A (J (p i)))=exteriorTFIMRegionalProposal L B := by
    funext i
    exact regionalCompressedPauli_embed D i.1.1 (hBD i.1.2) i.2
  have hI (X : Matrix (SpinConfig D×SpinConfig (SpinOutside D)) (SpinConfig D×SpinConfig (SpinOutside D)) ℂ) :
      A (P X)=G (A X) := by
    change A (gaussianHeisenbergLinearMap hR (fun i=>J (p i)) X)=
      gaussianHeisenbergLinearMap hG (exteriorTFIMRegionalProposal L B) (A X)
    have hpp (i : B×Fin 3) : (exteriorTFIMRegionalProposal L B i).IsHermitian :=
      pauliProposals_isHermitian L (i.1.1,i.2)
    rw [gaussianHeisenbergLinearMap_apply hR _ (fun i=>physicalEmbedding_hermitian J (hp i)),
      gaussianHeisenbergLinearMap_apply hG _ hpp]
    change A.toStarAlgHom (gaussianHeisenberg hR (fun i=>J (p i)) X)=_
    rw [physicalEmbedding_gaussianHeisenberg A.toStarAlgHom A.injective hR _ (fun i=>physicalEmbedding_hermitian J (hp i)),
      show (fun i=>A.toStarAlgHom (J (p i)))=exteriorTFIMRegionalProposal L B from hGq]
    have e (S T : SpinCutMatrix (Site L)) (hS : S.IsHermitian) (hT : T.IsHermitian) (e : S=T) :
        gaussianHeisenberg hS (exteriorTFIMRegionalProposal L B) (A X)=
          gaussianHeisenberg hT (exteriorTFIMRegionalProposal L B) (A X) := by subst T; rfl
    exact e _ _ _ _ hRq
  have hT (X : Matrix (SpinConfig D×SpinConfig (SpinOutside D)) (SpinConfig D×SpinConfig (SpinOutside D)) ℂ) :
      A ((t • P) X)=(t • G) (A X) := by
    change A (t • P X)=t • G (A X)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,hI]
    rfl
  exact fun X=>endExp_intertwine _ _ A.toStarAlgHom.toAlgHom.toLinearMap.toContinuousLinearMap hT X

end TFIMCKG
