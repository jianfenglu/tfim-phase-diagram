module
public import TFIMCKG.ExteriorRegionalLiftMoments
public import TFIMCKG.ExteriorRegionalIdleTensor
import all TFIMCKG.EntropyFinite

/-! Exact cut-to-ambient regrouping and equality of entropy differences
when the two Hamiltonians differ only on the exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
universe uA
variable {s : Type*} {a : Type uA} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a] [Nonempty a]

def exteriorRegAugmentedRegroup (W : Finset s) :
    (SpinConfig s×a) ≃ SpinConfig W×(SpinConfig (SpinOutside W)×a) :=
  ((spinRegisterSplit W).prodCongr (Equiv.refl a)).trans (exteriorRegionalIdleAssoc (m:=a) W)

def exteriorRegCutEmbed (D W : Finset s) :
    Matrix (SpinConfig D×a) (SpinConfig D×a) ℂ →⋆ₐ[ℂ]
      Matrix (SpinConfig W×(SpinConfig (SpinOutside W)×a)) (SpinConfig W×(SpinConfig (SpinOutside W)×a)) ℂ :=
  (exteriorRegisterReindex (exteriorRegAugmentedRegroup (a:=a) W)).toStarAlgHom.comp
    (regionalJointEmbedding (m:=a) D)

theorem exterior_reg_cut_embed_injective (D W : Finset s) :
    Function.Injective (exteriorRegCutEmbed (a:=a) D W) :=
  (exteriorRegisterReindex (exteriorRegAugmentedRegroup (a:=a) W)).injective.comp
    (regionalJointEmbedding_injective D)

theorem exterior_reg_ambient_idle_regroup (W : Finset s) (A : SpinCutMatrix s) :
    exteriorRegisterReindex (exteriorRegAugmentedRegroup (a:=a) W) (physicalIdleEmbedding (m:=a) A)=
      exteriorRegionalIdleTensor (m:=a) W A := by
  ext ⟨x,y,z⟩ ⟨x',y',z'⟩
  rfl

theorem exterior_reg_cut_embed_idle (D W : Finset s) (A : SpinCutMatrix D) :
    exteriorRegCutEmbed (a:=a) D W (physicalIdleEmbedding (m:=a) A)=
      exteriorRegionalIdleTensor (m:=a) W (spinInteriorStarEmbedding D A) := by
  change exteriorRegisterReindex (exteriorRegAugmentedRegroup (a:=a) W)
    (regionalJointEmbedding (m:=a) D (physicalIdleEmbedding (m:=a) A))=_
  rw [regionalJointEmbedding_idle]
  exact exterior_reg_ambient_idle_regroup W _

theorem exterior_reg_cut_embed_supported (D W : Finset s) (A : SpinCutMatrix D)
    (hA : spinInteriorStarEmbedding D A∈spinCutAlgebra (W:Set s)) :
    ∃ X : SpinCutMatrix W,
      exteriorRegCutEmbed (a:=a) D W (physicalIdleEmbedding (m:=a) A)=physicalIdleEmbedding X := by
  rw [←spinEmbedInterior_range] at hA
  obtain ⟨X,hX⟩ := hA
  refine ⟨X,?_⟩
  rw [exterior_reg_cut_embed_idle,←hX]
  exact exterior_regional_idle_tensor_inside W X

theorem exterior_reg_cut_entropy_difference_eq_of_sub
    (W : Finset s) (ρ τ : FaithfulDensityMatrix (SpinConfig W×a))
    (hMoments : compressedMomentsMatch W W ρ τ)
    {Q R : Matrix (SpinConfig W×a) (SpinConfig W×a) ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hDiff : compressedExterior W W (Q-R)) :
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)=
      umegakiEntropy ρ (gibbsDensity R hR)-umegakiEntropy τ (gibbsDensity R hR) := by
  have hm := hMoments (Q-R) (hQ.sub hR) hDiff
  simp only [umegakiEntropy_gibbsDensity,mul_sub,sub_mul,Matrix.trace_sub,Complex.sub_re] at *
  linarith only [hm]

end TFIMCKG
