module
public import TFIMCKG.EntropyFlowHermitianODE

/-! Exact matrix Hermiticity of V and its adjoint on the full operator
space. The hypotheses are the physical summability and Hermitian path
sources, not positivity or injectivity of the trial matrix. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

private theorem physical_commutes_star {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))
    (hA : ∀Y : Matrix n n ℂ,Y.IsHermitian →
      ((gaussianVectorizeEquiv n).symm (A (gaussianVectorizeEquiv n Y))).IsHermitian) :
    ∀ z, entropyFlowHilbertStar n (A z)=A (entropyFlowHilbertStar n z) := by
  intro z
  let v := gaussianVectorizeEquiv n
  let M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    v.symm.toLinearMap.comp (A.toLinearMap.comp v.toLinearMap)
  obtain ⟨Y,rfl⟩ := v.surjective z
  have hM (B : Matrix n n ℂ) : A (v B)=v (M B) := (v.apply_symm_apply _).symm
  rw [hM,entropyFlowHilbertStar_apply,entropyFlowHilbertStar_apply,hM]
  change v (M Y)ᴴ = v (M Yᴴ)
  apply congrArg v
  let H := Y+Yᴴ
  let S := Complex.I • (Y-Yᴴ)
  have hH : H.IsHermitian := by
    change (Y+Yᴴ)ᴴ=Y+Yᴴ
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]
  have hS : S.IsHermitian := by
    change (Complex.I • (Y-Yᴴ))ᴴ=Complex.I • (Y-Yᴴ)
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,
      RCLike.star_def,Complex.conj_I,←neg_sub Y Yᴴ,neg_smul,smul_neg,neg_neg]
  have hI : Complex.I*Complex.I=(-1:ℂ) := Complex.I_mul_I
  have hsplit : Y=(1/2:ℂ) • (H-Complex.I • S) := by
    unfold H S
    rw [smul_smul,hI,neg_smul,one_smul,sub_neg_eq_add]
    module
  have hMH : (M H).IsHermitian := hA H hH
  have hMS : (M S).IsHermitian := hA S hS
  rw [hsplit]
  simp only [map_smul,map_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hH.eq,hS.eq,hMH.eq,hMS.eq]

private theorem actualResidual_preserves_hermitian (L : ℕ) (b : Boundary)
    (K g A : ℝ) (x : Site L) (r₀ j : ℕ) (o Y : SpinCutMatrix (Site L))
    (ho : o.IsHermitian) (hY : Y.IsHermitian) :
    ((gaussianVectorizeEquiv _).symm
      (entropyFlowTFIMResidualOperator L b K g A x r₀ j o (gaussianVectorizeEquiv _ Y))).IsHermitian := by
  let hQ := hamiltonian_isHermitian L b K g
  let R := regionalExpansionScale r₀
  let Φ j := (regionalResidualChannel b K g A x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  have hO (j : ℕ) : (regionalResidualIterate Φ o j).IsHermitian := by
    induction j with
    | zero => exact ho
    | succ j ih =>
      let B := spinLightConeBall b x (R j)
      let t := Real.exp (A*(1+(R j:ℝ))^4)
      let p := exteriorTFIMRegionalProposal L B
      let X := regionalResidualIterate Φ o j
      let F := regionalResidualChannel b K g A x r₀ j
      have hu : F 1=1 := gaussianRegionalSemigroupCP_unital hQ p
        (fun _=>pauliProposals_isHermitian L _) t (Real.exp_pos _).le
      have ht := (entropyCanonicalKraus_of_unital_cp F hu).1 X
      change (F X)ᴴ=F X
      have hX : Xᴴ=X := ih.eq
      rw [ht]
      simp only [entropyKrausChannel,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,hX,mul_assoc]
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  let B := spinLightConeBall b x (R j)
  let t := Real.exp (A*(1+(R j:ℝ))^4)
  let p := exteriorTFIMRegionalProposal L B
  change (v.symm (entropyFlowEuclideanStep hQ p t (regionalResidualIterate Φ o j) (v Y))).IsHermitian
  rw [entropyFlowEuclideanStep_apply hQ p (fun _=>pauliProposals_isHermitian L _) t
    (Real.exp_pos _).le (regionalResidualIterate Φ o j) Y,v.symm_apply_apply]
  exact entropyFlowRegionalStep_preserves_hermitian hQ p (fun _=>pauliProposals_isHermitian L _)
    t (Real.exp_pos _).le (regionalResidualIterate Φ o j) Y (hO j) hY

set_option maxHeartbeats 700000 in
theorem entropyFlow_exactGenerator_commutes_star (L : ℕ) (b : Boundary) (K g A : ℝ)
    {q : Type*} [Fintype q] (i : q→Site L) (r₀ : ℕ) (X : q→SpinCutMatrix (Site L))
    (hX : ∀x,(X x).IsHermitian) :
    let hQ := hamiltonian_isHermitian L b K g
    let T (x : q) (j : ℕ) := entropyFlowTFIMResidualOperator L b K g A (i x) r₀ j (entropyFlowCenter hQ (X x))
    let J := entropyFlowHilbertStar (SpinConfig (Site L))
    (∀x,Summable (T x)) →
    ∀z,J (entropyFlowTFIMExactGenerator L b K g A i r₀ X z)=
      entropyFlowTFIMExactGenerator L b K g A i r₀ X (J z) := by
  intro hQ T J hS z
  let W := entropyFlowEuclideanRotation (entropyFlowRotation hQ (∑x,X x))
  have hW : J (W z)=W (J z) := by
    apply physical_commutes_star W _ z
    intro Y hY
    rw [show W (gaussianVectorizeEquiv _ Y)=_ from entropyFlowEuclideanRotation_apply _ _,
      (gaussianVectorizeEquiv _).symm_apply_apply]
    apply entropyFlowRotation_preserves_hermitian hQ _ hY
    change (∑x,X x)ᴴ=∑x,X x
    simp only [Matrix.conjTranspose_sum,fun x=>(hX x).eq]
  have hR (x : q) : J ((∑'j,T x j) z)=(∑'j,T x j) (J z) := by
    let Ev (y : ExteriorSpinHilbert (Site L)) : EntropyFlowSpinOp L →L[ℂ] ExteriorSpinHilbert (Site L) :=
      ContinuousLinearMap.apply ℂ _ y
    have he (y : ExteriorSpinHilbert (Site L)) : (∑'j,T x j) y=∑'j,Ev y (T x j) :=
      (Ev y).map_tsum (hS x)
    rw [he z,he (J z),J.map_tsum ((hS x).mapL (Ev z))]
    apply congrArg tsum
    funext j
    exact physical_commutes_star (T x j)
      (fun Y hY=>actualResidual_preserves_hermitian L b K g A (i x) r₀ j
        (entropyFlowCenter hQ (X x)) Y (entropyFlowCenter_hermitian hQ (hX x)) hY) z
  change J (((∑x,∑'j,T x j)+W) z)=((∑x,∑'j,T x j)+W) (J z)
  rw [add_apply,add_apply,map_add,hW,
    sum_apply,sum_apply,map_sum]
  exact congrArg (fun a=>a+W (J z)) (Finset.sum_congr rfl fun x _=>hR x)

end TFIMCKG
