module
public import TFIMCKG.ExteriorAmplifiedHeat
public import TFIMCKG.GaussianPhysicalNaturality
public import TFIMCKG.ExteriorCommonCollarCut

/-! Literal idle amplification of the physical Heisenberg generator
and semigroup. Identities hold on every block, not only tensor products
with an identity in the idle register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder BigOperators Kronecker

variable {n a j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a] [Fintype j]

def exteriorFirstIdleEmbedding : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (a×n) (a×n) ℂ where
  toFun A := (1:Matrix a a ℂ)⊗ₖA
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_zero' := by ext i j; simp [Matrix.kroneckerMap]
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [←Matrix.mul_kronecker_mul,one_mul]
  commutes' r := by
    change (1:Matrix a a ℂ)⊗ₖ(algebraMap ℂ (Matrix n n ℂ) r) = _
    rw [Algebra.algebraMap_eq_smul_one,Matrix.kronecker_smul,Matrix.one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

theorem exteriorFirstIdleEmbedding_injective :
    Function.Injective (exteriorFirstIdleEmbedding (a:=a) (n:=n)) := by
  intro A B h
  let i : a := Classical.choice inferInstance
  ext u v
  have h' := congrArg (fun X : Matrix (a×n) (a×n) ℂ=>X (i,u) (i,v)) h
  change (1:Matrix a a ℂ) i i*A u v=(1:Matrix a a ℂ) i i*B u v at h'
  simpa using h'

def exteriorHeatBlockLinear (i k : a) : Matrix (a×n) (a×n) ℂ→ₗ[ℂ]Matrix n n ℂ where
  toFun X := exteriorHeatBlock X i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Matrix.Norms.L2Operator in
def exteriorHeatBlockCLM (i k : a) : Matrix (a×n) (a×n) ℂ→L[ℂ]Matrix n n ℂ :=
  (exteriorHeatBlockLinear i k).toContinuousLinearMap

open scoped Matrix.Norms.L2Operator in
theorem exterior_kronecker_jump_block (J : Matrix n n ℂ) (X : Matrix (a×n) (a×n) ℂ) (i k : a) :
    exteriorHeatBlock (heisenbergJumpDissipator ((1:Matrix a a ℂ)⊗ₖJ) X) i k =
      heisenbergJumpDissipator J (exteriorHeatBlock X i k) := by
  let E := exteriorFirstIdleEmbedding (a:=a) (n:=n)
  let b := exteriorHeatBlockCLM (n:=n) i k
  change b (heisenbergJumpDissipator (E J) X)=_
  have hstar : (E J)ᴴ=E Jᴴ := (map_star E J).symm
  unfold heisenbergJumpDissipator
  rw [hstar,←map_mul,map_sub,map_smul,map_add]
  change exteriorHeatBlock ((E Jᴴ)*X*(E J)) i k-(1/2:ℂ) •
    (exteriorHeatBlock ((E (Jᴴ*J))*X) i k+exteriorHeatBlock (X*(E (Jᴴ*J))) i k)=_
  change exteriorHeatBlock (((1:Matrix a a ℂ)⊗ₖJᴴ)*X*((1:Matrix a a ℂ)⊗ₖJ)) i k-
    (1/2:ℂ) • (exteriorHeatBlock (((1:Matrix a a ℂ)⊗ₖ(Jᴴ*J))*X) i k+
      exteriorHeatBlock (X*((1:Matrix a a ℂ)⊗ₖ(Jᴴ*J))) i k)=_
  rw [exteriorHeatBlock_kronecker_right,exteriorHeatBlock_kronecker_left,
    exteriorHeatBlock_kronecker_left,exteriorHeatBlock_kronecker_right]

open scoped Matrix.Norms.Operator in
private theorem exterior_gaussian_dissipative_integral_block
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ)
    (X : Matrix (a×n) (a×n) ℂ) (i k : a) :
    let E := exteriorFirstIdleEmbedding (a:=a) (n:=n)
    exteriorHeatBlock (∫ z : ℝ,gaussianWeight z •
      heisenbergJumpDissipator (gaussianJump (E Q) (E S) z) X) i k =
    ∫ z : ℝ,gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q S z) (exteriorHeatBlock X i k) := by
  intro E
  let b := ((exteriorHeatBlockLinear (n:=n) i k).restrictScalars ℝ).toContinuousLinearMap
  let f (z : ℝ) := gaussianWeight z • heisenbergJumpDissipator (gaussianJump (E Q) (E S) z) X
  change b (∫ z : ℝ,f z)=_
  have hE := exteriorFirstIdleEmbedding_injective (a:=a) (n:=n)
  have hR := physicalEmbedding_hermitian E hQ
  have hF := integrable_weighted_gaussianJump hR (E S)
    (fun J=>heisenbergJumpDissipator J X) (by unfold heisenbergJumpDissipator;fun_prop)
  have hi : (∫ z : ℝ,b (f z))=b (∫ z : ℝ,f z) := b.integral_comp_comm (φ:=f) hF
  rw [←hi]

  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change b (gaussianWeight z • heisenbergJumpDissipator (gaussianJump (E Q) (E S) z) X) =
    gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q S z) (exteriorHeatBlock X i k)
  rw [map_smul,←physicalEmbedding_gaussianJump E hE]
  congr 1
  exact exterior_kronecker_jump_block (gaussianJump Q S z) X i k

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1100000 in
theorem exterior_gaussian_observable_generator_amplified {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) :
    let E := exteriorFirstIdleEmbedding (a:=a) (n:=n)
    let hR := physicalEmbedding_hermitian E hQ
    (gaussianHeisenbergLinearMap hR (fun i=>E (p i))).toContinuousLinearMap =
      exteriorHeatAmplified (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap := by
  intro E hR
  have hE := exteriorFirstIdleEmbedding_injective (a:=a) (n:=n)
  have hpE (i : j) : (E (p i)).IsHermitian := physicalEmbedding_hermitian E (hp i)
  ext X ⟨i,u⟩ ⟨k,v⟩
  let b := exteriorHeatBlockCLM (n:=n) i k
  have hT : b (gaussianHeisenberg hR (fun i=>E (p i)) X) =
      gaussianHeisenberg hQ p (b X) := by
    unfold gaussianHeisenberg
    rw [←physicalEmbedding_gaussianCoherent E hE hQ p hp,map_add,map_smul,map_sub,map_sum]
    let C := gaussianCoherent hQ p
    have hb₁ : b (E C*X)=C*b X := exteriorHeatBlock_kronecker_left X C i k
    have hb₂ : b (X*E C)=b X*C := exteriorHeatBlock_kronecker_right X C i k
    rw [hb₁,hb₂]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact exterior_gaussian_dissipative_integral_block hQ (p l) X i k
  change gaussianHeisenbergLinearMap hR (fun i=>E (p i)) X (i,u) (k,v)=
    gaussianHeisenbergLinearMap hQ p (exteriorHeatBlock X i k) u v
  rw [gaussianHeisenbergLinearMap_apply hR _ hpE,gaussianHeisenbergLinearMap_apply hQ p hp]
  exact congrArg (fun Y : Matrix n n ℂ=>Y u v) hT

theorem exterior_gaussian_observable_semigroup_amplified {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) :
    let E := exteriorFirstIdleEmbedding (a:=a) (n:=n)
    let hR := physicalEmbedding_hermitian E hQ
    NormedSpace.exp (t • (gaussianHeisenbergLinearMap hR (fun i=>E (p i))).toContinuousLinearMap) =
      exteriorHeatAmplified (NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)) := by
  intro E hR
  rw [exterior_gaussian_observable_generator_amplified hQ p hp,exteriorHeatAmplified_exp_smul]

universe uIdle

/-- Lemma 5.1(iii) in complete norm: the same error holds for the
literal amplification of both channels on every finite idle space. -/
theorem exterior_common_collar_heisenberg_cb (K g : ℝ) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L)) (r : ℕ),0<r →
      (∀ x∈B,spinLightConeBall b x (r+1)⊆S) →
      ∀ (t : ℝ),0≤t →
      ∀ {a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a],
      let hQ := hamiltonian_isHermitian L b K g
      let hR := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
      let p (i : B×Fin 3) := pauliProposals L (i.1.1,i.2)
      let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
      let H := (gaussianHeisenbergLinearMap hR p).toContinuousLinearMap
      ‖exteriorHeatAmplified (a:=a) (NormedSpace.exp (t • G))-
        exteriorHeatAmplified (a:=a) (NormedSpace.exp (t • H))‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := by
  obtain ⟨C,c,hC,hc,hh⟩ := exterior_common_collar_regional_observables.{uIdle} K g
  refine ⟨C,c,hC,hc,?_⟩
  intro L b B S r hr hS t ht a _ _ _ hQ hR p G H
  let E := exteriorFirstIdleEmbedding (a:=a) (n:=SpinConfig (Site L))
  have hE : Function.Injective E := exteriorFirstIdleEmbedding_injective
  have hp (i : B×Fin 3) : (p i).IsHermitian := pauliProposals_isHermitian L _
  have hQ' := physicalEmbedding_hermitian E hQ
  have hR' := physicalEmbedding_hermitian E hR
  have hzero : (0 : Matrix (a×SpinConfig (Site L)) (a×SpinConfig (Site L)) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hs := (hh L b B S r hr hS E hE 0 hzero (fun x hx T hT => Commute.zero_left _)).2 t ht
  have hq : exteriorHeatAmplified (a:=a) (NormedSpace.exp (t • G)) =
      NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ' (fun i=>E (p i))).toContinuousLinearMap) :=
    (exterior_gaussian_observable_semigroup_amplified hQ p hp t).symm
  have hr' : exteriorHeatAmplified (a:=a) (NormedSpace.exp (t • H)) =
      NormedSpace.exp (t • (gaussianHeisenbergLinearMap hR' (fun i=>E (p i))).toContinuousLinearMap) :=
    (exterior_gaussian_observable_semigroup_amplified hR p hp t).symm
  rw [hq,hr']
  simpa only [add_zero] using hs

end TFIMCKG
