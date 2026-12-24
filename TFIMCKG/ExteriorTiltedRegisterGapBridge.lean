module
public import TFIMCKG.ExteriorTiltedCubicProp64
public import TFIMCKG.ExteriorRegionalHeatTiltBound
public import TFIMCKG.ExteriorDoubledCutEnvelope

/-! The exact reindexing between the literal physical Gaussian heat
sampler and the regional register of Cor.6.3. The generator intertwines
by equality of the genuine Gaussian parent form and self-adjointness,
not by a surrogate conditional expectation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Kronecker
variable {n v j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype v] [DecidableEq v] [Nonempty v] [Fintype j]

def exteriorTiltVecReindex (e : n≃v) :
    EuclideanSpace ℂ (n×n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (v×v) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e.prodCongr e)

theorem exterior_tilt_vec_reindex_apply (e : n≃v) (Y : Matrix n n ℂ) :
    exteriorTiltVecReindex e (gaussianVectorizeEquiv n Y)=
      gaussianVectorizeEquiv v (exteriorRegisterReindex e Y) := by
  ext1 a
  rcases a with ⟨a,b⟩
  rfl

theorem exterior_tilt_gibbs_sqrt_cfc {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    CFC.sqrt (gibbsDensity Q hQ).matrix=gibbsSqrt Q hQ := by
  apply CFC.sqrt_unique
  · exact gibbsSqrt_mul_self Q hQ
  · exact (gibbsSqrt_posDef Q hQ).posSemidef.nonneg

theorem exterior_tilt_vector_parent_energy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀x,(p x).IsHermitian) (Y : Matrix n n ℂ) :
    -(inner ℂ (gaussianVectorizeEquiv n Y)
      (gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y))).re=gaussianParentForm Q p Y := by
  rw [gaussianVectorGenerator_vec,gaussianVectorize_inner,gaussianHSPairing,
    gaussianParentForm_eq_neg_doubledGenerator hQ p hp Y,Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re]

set_option maxHeartbeats 1100000 in
theorem exterior_tilt_reindex_heat (e : n≃v) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀x,(p x).IsHermitian) (t : ℝ) :
    let R := exteriorRegisterReindex e
    let hR := physicalEmbedding_hermitian R.toStarAlgHom hQ
    let V := exteriorTiltVecReindex e
    V.toContinuousLinearEquiv.conjContinuousAlgEquiv (exteriorDoubledHeatEuclidean hQ p t)=
      exteriorDoubledHeatEuclidean hR (fun j=>R (p j)) t := by
  intro R hR V
  let E := V.toContinuousLinearEquiv.conjContinuousAlgEquiv
  let T := (gaussianVectorGenerator hQ p).toContinuousLinearMap
  let p' j := R (p j)
  let T' := (gaussianVectorGenerator hR p').toContinuousLinearMap
  have hp' (j : j) : (p' j).IsHermitian := physicalEmbedding_hermitian R.toStarAlgHom (hp j)
  have hs : (E T).toLinearMap.IsSymmetric := by
    intro x y
    obtain ⟨x,rfl⟩ := V.surjective x
    obtain ⟨y,rfl⟩ := V.surjective y
    change inner ℂ (V (T (V.symm (V x)))) (V y)=inner ℂ (V x) (V (T (V.symm (V y))))
    rw [V.symm_apply_apply,V.symm_apply_apply,V.inner_map_map,V.inner_map_map]
    exact gaussianVectorGenerator_isSymmetric hQ p hp x y
  have hs' : T'.toLinearMap.IsSymmetric := gaussianVectorGenerator_isSymmetric hR p' hp'
  have he : E T=T' := by
    have hDiff : ‖E T-T'‖≤0 := by
      refine exterior_symmetric_norm_le_of_unit_form (E T-T') (hs.sub hs') 0 le_rfl ?_
      intro z _
      obtain ⟨z,rfl⟩ := V.surjective z
      obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
      let y := gaussianVectorizeEquiv n Y
      have h₁ : -(inner ℂ (V y) (E T (V y))).re=gaussianParentForm Q p Y := by
        change -(inner ℂ (V y) (V (T (V.symm (V y))))).re=_
        rw [V.symm_apply_apply,V.inner_map_map]
        exact exterior_tilt_vector_parent_energy hQ p hp Y
      have h₂ : -(inner ℂ (V y) (T' (V y))).re=gaussianParentForm Q p Y := by
        change -(inner ℂ (exteriorTiltVecReindex e (gaussianVectorizeEquiv n Y))
          (T' (exteriorTiltVecReindex e (gaussianVectorizeEquiv n Y)))).re=_
        rw [exterior_tilt_vec_reindex_apply]
        exact (exterior_tilt_vector_parent_energy hR p' hp' (R Y)).trans
          (exteriorRegisterReindex_parent e Q Y p)
      change |(inner ℂ (V y) ((E T-T') (V y))).re|≤0
      simp only [sub_apply,inner_sub_right,Complex.sub_re]
      have hh : (inner ℂ (V y) (E T (V y))).re-(inner ℂ (V y) (T' (V y))).re=0 := by
        linarith only [h₁,h₂]
      rw [hh,abs_zero]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hDiff)
  rw [exterior_doubled_heat_eq_generator_exp,exterior_doubled_heat_eq_generator_exp]
  change E (NormedSpace.exp (t • T))=NormedSpace.exp (t • T')
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) :=
    .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (v×v)→L[ℂ]EuclideanSpace ℂ (v×v)) :=
    .restrictScalars ℚ ℂ _
  let A := E.toAlgHom
  have hc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hExp := NormedSpace.map_exp A hc (t • T)
  have hScaled : A (t • T)=t • T' := by
    change E ((t:ℂ) • T)=(t:ℂ) • T'
    rw [map_smul,he]
  rw [hScaled] at hExp
  exact hExp

theorem exterior_tilt_reindex_clm_norm (e : n≃v)
    (A : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) :
    ‖(exteriorTiltVecReindex e).toContinuousLinearEquiv.conjContinuousAlgEquiv A‖=‖A‖ := by
  let V := exteriorTiltVecReindex e
  let E := V.toContinuousLinearEquiv.conjContinuousAlgEquiv
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖V (A (V.symm z))‖≤‖A‖*‖z‖
    rw [V.norm_map,←V.symm.norm_map z]
    exact A.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have hh := (E A).le_opNorm (V z)
    change ‖V (A (V.symm (V z)))‖≤‖E A‖*‖V z‖ at hh
    simpa only [V.symm_apply_apply,V.norm_map] using hh

set_option maxHeartbeats 1500000 in
theorem exterior_tilted_physical_heat_original
    (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (A : ExteriorLROp (Site L)) (hA : ‖A‖≤1) (a η t : ℝ)
    (ha : 0≤a) (hη : 0<η) (hη₁ : η≤1) (ht : 0<t) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := exteriorTFIMRegionalProposal L B
    (∀ F : SpinCutMatrix (Site L),∀hF : F.IsHermitian,
      F∈spinCutAlgebra ((B:Set (Site L))ᶜ) →
      ‖A (gaussianVectorizeEquiv _ (gibbsSqrt (Q+F) (hQ.add hF)))‖≤a) →
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    let M := 1/(2*Real.exp 1*t)
    ‖A.comp (exteriorDoubledHeatEuclidean hQ p t)‖≤2*a+4*(Real.sqrt (Real.sqrt (2*η))+
      Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M))) := by
  intro Q hQ p hTilt C M
  let e := spinRegisterSplit B
  let R := exteriorRegisterReindex e
  let V := exteriorTiltVecReindex e
  let E := V.toContinuousLinearEquiv.conjContinuousAlgEquiv
  let A' := E A
  have hA' : ‖A'‖≤1 := (exterior_tilt_reindex_clm_norm e A).trans_le hA
  have hh := exterior_tfim_physical_heat_tilt_bound L B b K g A' hA' a η t ha hη hη₁ ht
  apply le_trans _ (hh ?_)
  · let P := exteriorDoubledHeatEuclidean hQ p t
    have hP := exterior_tilt_reindex_heat e hQ p (fun j=>pauliProposals_isHermitian L _) t
    have hC : E (A.comp P)=(E A).comp (E P) := map_mul E _ _
    have he := (congrArg norm hC).symm
    rw [exterior_tilt_reindex_clm_norm e (A.comp P)] at he
    rw [←he]
    exact le_of_eq (congrArg (fun P'=>‖A'.comp P'‖) hP)
  · intro F hF
    let F₀ := spinEmbedExterior B F
    have hF₀S : F₀∈spinCutAlgebra ((B:Set (Site L))ᶜ) := spinEmbedExterior_mem B F
    have hE : R F₀=(1:SpinCutMatrix B)⊗ₖF := by
      change exteriorRegisterReindex e (spinEmbedExterior B F) = _
      ext i j
      rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries]
      change ((1:SpinCutMatrix B)⊗ₖF) (e (e.symm i)) (e (e.symm j)) = _
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    have hF₀ : F₀.IsHermitian := by
      change star F₀=F₀
      apply R.injective
      change R (star F₀)=R F₀
      rw [map_star,hE]
      exact hF
    have hH := congrArg (fun T=>R Q+T) hE
    have hQ₁ : (R (Q+F₀)).IsHermitian := physicalEmbedding_hermitian R.toStarAlgHom (hQ.add hF₀)
    have hH' : R (Q+F₀)=R Q+((1:SpinCutMatrix B)⊗ₖF) :=
      (map_add R _ _).trans hH
    have hx {H H' : Matrix (SpinConfig B × SpinConfig (SpinOutside B))
        (SpinConfig B × SpinConfig (SpinOutside B)) ℂ} (h1 : H.IsHermitian) (h2 : H'.IsHermitian) (he : H=H') :
        (gibbsDensity H h1).matrix=(gibbsDensity H' h2).matrix := by subst H'; rfl
    let Hdest := R Q+((1:SpinCutMatrix B)⊗ₖF)
    have hhDest : Hdest.IsHermitian := (physicalEmbedding_hermitian R.toStarAlgHom hQ).add hF
    have hG : (gibbsDensity Hdest hhDest).matrix=R (gibbsDensity (Q+F₀) (hQ.add hF₀)).matrix :=
      (hx hQ₁ hhDest hH').symm.trans (exterior_reindex_gibbs_matrix e (hQ.add hF₀))
    let Y := gibbsSqrt (Q+F₀) (hQ.add hF₀)
    have hS : CFC.sqrt (gibbsDensity Hdest hhDest).matrix=R Y :=
      (congrArg CFC.sqrt hG).trans
        ((exterior_reindex_sqrt_psd e (gibbsDensity (Q+F₀) (hQ.add hF₀)).posDef.posSemidef).trans
          (congrArg R (exterior_tilt_gibbs_sqrt_cfc (hQ.add hF₀))))
    change ‖A' (gaussianVectorizeEquiv _ (CFC.sqrt (gibbsDensity Hdest hhDest).matrix))‖≤a
    rw [hS,←exterior_tilt_vec_reindex_apply e Y]
    change ‖V (A (V.symm (V (gaussianVectorizeEquiv _ Y))))‖≤a
    rw [V.symm_apply_apply,V.norm_map]
    exact hTilt F₀ hF₀ hF₀S

end TFIMCKG
