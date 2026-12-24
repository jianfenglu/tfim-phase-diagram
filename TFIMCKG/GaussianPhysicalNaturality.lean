module
public import TFIMCKG.RegionalNestedExterior
public import TFIMCKG.RegionalCutDimensions
import all TFIMCKG.TraceMixing

/-! The exact CKG dynamics commutes with every unital physical matrix
embedding, e.g. a cut subsystem tensored with any spectator. This is
proved in the time-domain formula, including the coherent correction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators
variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]

section Mat
open scoped Matrix.Norms.Operator

private theorem gnIntegral (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    (f : ℝ→Matrix n n ℂ) : E (∫x,f x)=∫x,E (f x) := by
  let T := E.toAlgHom.toLinearMap
  obtain ⟨K,_,hK⟩ := T.injective_iff_antilipschitz.mp he
  exact (T.toContinuousLinearMap.integral_comp_comm' (K:=K) hK f).symm

private theorem gnReal (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (x : ℝ) (A : Matrix n n ℂ) :
    E (x • A)=x • E A := by simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]

private theorem gnStar (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (A : Matrix n n ℂ) :
    E Aᴴ=(E A)ᴴ := map_star E A

theorem physicalEmbedding_gaussianJump (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    (Q S : Matrix n n ℂ) (z : ℝ) : E (gaussianJump Q S z)=gaussianJump (E Q) (E S) z := by
  simp only [gaussianJump,gnIntegral E he,map_smul,physicalEmbedding_heisenbergTime]

private theorem gnPair (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    (Q S : Matrix n n ℂ) (s v z : ℝ) : E (shiftedRatePair Q S s v z)=shiftedRatePair (E Q) (E S) s v z := by
  simp only [shiftedRatePair,gnReal,map_mul,physicalEmbedding_heisenbergTime,physicalEmbedding_gaussianJump E he]

theorem physicalEmbedding_gaussianCoherent (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) :
    E (gaussianCoherent hQ p)=gaussianCoherent (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) := by
  rw [gaussianCoherent_realTime_shifted_integral hQ p hp,gaussianCoherent_realTime_shifted_integral _ _ (fun i=>physicalEmbedding_hermitian E (hp i))]
  simp only [map_smul,gnIntegral E he,gnReal,map_sub,map_sum,gnPair E he]

theorem physicalEmbedding_gaussianHeisenberg (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (X : Matrix n n ℂ) :
    E (gaussianHeisenberg hQ p X)=gaussianHeisenberg (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) (E X) := by
  simp only [gaussianHeisenberg,heisenbergJumpDissipator,map_add,map_smul,map_sub,map_mul,map_sum,
    gnIntegral E he,gnReal,gnStar,physicalEmbedding_gaussianJump E he,physicalEmbedding_gaussianCoherent E he hQ p hp]
end Mat

section Physical
open scoped Matrix.Norms.L2Operator

theorem physicalEmbedding_gaussianHeisenbergEvolution [Nonempty n] [Nonempty m]
    (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (t : ℝ) (X : Matrix n n ℂ) :
    E (NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap) X)=
    NormedSpace.exp (t • (gaussianHeisenbergLinearMap (physicalEmbedding_hermitian E hQ) (fun i=>E (p i))).toContinuousLinearMap) (E X) := by
  let J := E.toAlgHom.toLinearMap.toContinuousLinearMap
  apply endExp_intertwine (J:=J)
  intro A
  change E (t • gaussianHeisenbergLinearMap hQ p A)=t • gaussianHeisenbergLinearMap _ _ (E A)
  rw [gnReal,gaussianHeisenbergLinearMap_apply hQ p hp,gaussianHeisenbergLinearMap_apply _ _ (fun i=>physicalEmbedding_hermitian E (hp i)),physicalEmbedding_gaussianHeisenberg E he hQ p hp]

end Physical
end TFIMCKG
