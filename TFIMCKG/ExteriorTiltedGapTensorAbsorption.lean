module
public import TFIMCKG.ExteriorTiltedGapCoarseCut
public import TFIMCKG.ProductTensorNumber

/-! Corrected excitation-number absorption. The cutoff cost below is a
fourth power of the *quartic* coarse radius, a conservative sufficient
choice. No hidden R² loss or arbitrary-input density normalization. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Kronecker
variable {L : ℕ}

theorem exterior_tilt_isometry_conj_norm {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (E : V ≃ₗᵢ[ℂ] W) (A : V→L[ℂ]V) :
    ‖E.toContinuousLinearEquiv.conjContinuousAlgEquiv A‖=‖A‖ := by
  let C := E.toContinuousLinearEquiv.conjContinuousAlgEquiv
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖E (A (E.symm z))‖≤‖A‖*‖z‖
    rw [E.norm_map,←E.symm.norm_map z]
    exact A.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have hh := (C A).le_opNorm (E z)
    change ‖E (A (E.symm (E z)))‖≤‖C A‖*‖E z‖ at hh
    simpa only [E.symm_apply_apply,E.norm_map] using hh

set_option maxHeartbeats 1800000 in
theorem exterior_tilted_tensor_number_bound :
    ∃ C : ℝ,0≤C ∧
    ∀ (L : ℕ) (b : Boundary) (A : Site L→ExteriorLROp (Site L)) (ε : ℝ),0≤ε →
      (∀ i,A i (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L)))=0) →
      (∀ (i : Site L) (l : ℕ),∃ A₀,exteriorDoubledLocalCLM
        (spinLightConeBall b i l:Set (Site L)) A₀ ∧ ‖A i-A₀‖≤ε/(1+(l:ℝ))^4) →
      ∀ y : ExteriorSpinHilbert (Site L),∑i,‖A i y‖^2≤
        (C*ε)^2*(∑i : Site L,‖exteriorTiltVacuumComplement i y‖^2) := by
  obtain ⟨C,hC,hNum⟩ := productNumber_bound_of_tensor_cuts
  refine ⟨C,hC,?_⟩
  intro L b A ε hε hΩ hCut y
  let B := exteriorTiltProductONB (Site L)
  let W := B.repr.symm
  let E := W.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
  let e := Matrix.toEuclideanCLM (n:=ExcConfig (Site L)) (𝕜:=ℂ)
  let M (A : ExteriorLROp (Site L)) := e.symm (E A)
  let K (i : Site L) (_ : Unit) := M (A i)
  have he (A : ExteriorLROp (Site L)) : e (M A)=E A := e.apply_symm_apply _
  have hNorm (A : ExteriorLROp (Site L)) : ‖M A‖=‖A‖ := by
    rw [Matrix.cstar_norm_def,he]
    exact exterior_tilt_isometry_conj_norm W.symm A
  have hSub (A B : ExteriorLROp (Site L)) : M (A-B)=M A-M B := by
    unfold M
    rw [map_sub,map_sub]
  have hAct (A : ExteriorLROp (Site L)) (v : EuclideanSpace ℂ (ExcConfig (Site L))) :
      WithLp.toLp 2 ((M A).mulVec (WithLp.ofLp v))=W.symm (A (W v)) := by
    have h := congrFun (congrArg DFunLike.coe (he A)) v
    exact h
  have hVac : ∀ x j,(K x j).mulVec (Pi.single (0:ExcConfig (Site L)) (1:ℂ))=0 := by
    intro i _
    have hv := hAct (A i) (EuclideanSpace.single (0:ExcConfig (Site L)) (1:ℂ))
    change (M (A i)).mulVec (Pi.single 0 1)=0
    rw [B.repr_symm_single,hΩ,map_zero] at hv
    exact congrArg WithLp.ofLp hv
  have hTensor (i : Site L) (l : ℕ) :
      let S := spinLightConeBall b i l
      let e := (excitationSplit S).symm
      ∃ T : Unit→Matrix (ExcConfig S) (ExcConfig S) ℂ,∀z,
        excitationColumnMass (fun j=>(K i j).submatrix e e-
          (T j⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ))) z≤
        (ε/(1+(l:ℝ))^4)^2*excitationVectorMass z := by
    intro S r
    obtain ⟨A₀,hA₀,hDif⟩ := hCut i l
    obtain ⟨G,hG⟩ := exterior_tilt_weyl_product_support S A₀ hA₀
    refine ⟨fun _=>G,fun z=>?_⟩
    let D := ((M (A i)).submatrix r r-(M A₀).submatrix r r)
    have hD : ‖D‖≤ε/(1+(l:ℝ))^4 := by
      have hD' : D=exteriorRegisterReindex r.symm (M (A i-A₀)) := by
        rw [hSub]
        ext x y
        rfl
      rw [hD']
      exact ((exteriorRegisterReindex_norm r.symm (M (A i-A₀))).trans (hNorm _)).trans_le hDif
    have hM : excitationVectorMass (D.mulVec z)≤(ε/(1+(l:ℝ))^4)^2*excitationVectorMass z := by
      let x := WithLp.toLp 2 z
      have h := D.l2_opNorm_mulVec x
      change ‖WithLp.toLp 2 (D.mulVec z)‖≤‖D‖*‖x‖ at h
      have h' := pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) 2
      simpa only [EuclideanSpace.norm_sq_eq,excitationVectorMass,mul_pow,x] using h'
    change (∑ j : Unit,excitationVectorMass
      ((((M (A i)).submatrix r r-G⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ))).mulVec z))≤_
    rw [Fintype.sum_unique]
    have hG' : (M A₀).submatrix r r=G⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ) := hG
    rw [←hG']
    exact hM
  have hLocal := hNum L b K ε hε hVac hTensor (WithLp.ofLp (W.symm y))
  have hOne (i : Site L) : excitationColumnMass (K i) (WithLp.ofLp (W.symm y))=‖A i y‖^2 := by
    unfold excitationColumnMass K
    rw [Fintype.sum_unique]
    have h := hAct (A i) (W.symm y)
    rw [W.apply_symm_apply] at h
    rw [←W.symm.norm_map (A i y),←h,EuclideanSpace.norm_sq_eq]
    rfl
  simp_rw [hOne] at hLocal
  rw [exterior_tilt_number_mass_exact]
  exact hLocal

end TFIMCKG
