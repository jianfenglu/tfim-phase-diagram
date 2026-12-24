module
public import TFIMCKG.ExteriorPositiveParts
public import TFIMCKG.ExteriorHeatTestScalars
public import TFIMCKG.ExteriorTiltedVectorApprox
public import TFIMCKG.ExteriorHeatVectorCoords

/-! Lemma 4.9: test an arbitrary Hilbert–Schmidt contraction after a
physical Gaussian heat filter, using only exterior-tilted Gibbs inputs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

private theorem small_mul_sqrt_of_small_mul {c v M : ℝ} (hc : 0≤c) (hc₁ : c≤1) (hv : 0≤v)
    (h : c*v≤M) : c*Real.sqrt v≤Real.sqrt M := by
  have he := Real.sqrt_mul (sq_nonneg c) v
  rw [Real.sqrt_sq hc] at he
  rw [←he]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]) hv).trans h)

theorem exterior_weighted_tilt_scalar {w η C v M : ℝ} (hw : 0≤w) (hw₁ : w≤1)
    (hη : 0≤η) (hC : 0≤C) (hv : 0≤v) (hE : w^2*v≤M) :
    w*Real.sqrt (Real.sqrt (2*(η+C*Real.sqrt v))) ≤
      Real.sqrt (Real.sqrt (2*η))+Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M)) := by
  have hq : w^2≤1 := by nlinarith only [hw,hw₁,mul_nonneg hw (sub_nonneg.mpr hw₁)]
  have h₁ := small_mul_sqrt_of_small_mul (sq_nonneg w) hq hv hE
  have h₂ := small_mul_sqrt_of_small_mul (sq_nonneg w) hq (Real.sqrt_nonneg v) h₁
  have h₃ := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq hw] at h₃
  have hh₀ := exterior_sqrt_sum_le (u:=2*η) (v:=2*C*Real.sqrt v) (by positivity) (by positivity)
  have hh₁ := exterior_sqrt_sum_le (u:=Real.sqrt (2*η)) (v:=Real.sqrt (2*C*Real.sqrt v))
    (by positivity) (by positivity)
  have hh := (Real.sqrt_le_sqrt hh₀).trans hh₁
  rw [show 2*(η+C*Real.sqrt v)=2*η+2*C*Real.sqrt v by ring]
  apply (mul_le_mul_of_nonneg_left hh hw).trans
  rw [mul_add,Real.sqrt_mul (by positivity : 0≤2*C),
    Real.sqrt_mul (Real.sqrt_nonneg (2*C))]
  apply add_le_add (mul_le_of_le_one_left (by positivity) hw₁)
  calc
    _ = Real.sqrt (Real.sqrt (2*C))*(w*Real.sqrt (Real.sqrt (Real.sqrt v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)

theorem exterior_unnormalized_tilt_vector {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (A : EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n))
    (X : Matrix n n ℂ) (hX : X.PosSemidef) (hX₁ : cutHSNorm X≤1)
    (a η C M : ℝ) (ha : 0≤a) (hη : 0≤η) (hC : 0≤C)
    (hE : gaussianParentForm Q p X≤M)
    (hlocal : ∀ r : Matrix n n ℂ, r.PosSemidef → (Matrix.trace r=(1:ℂ)) →
      ‖A (gaussianVectorizeEquiv n (CFC.sqrt r))‖ ≤
        a+Real.sqrt (Real.sqrt (2*(η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r)))))) :
    ‖A (gaussianVectorizeEquiv n X)‖ ≤ cutHSNorm X*a+
      (Real.sqrt (Real.sqrt (2*η))+Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M))) := by
  let w := cutHSNorm X
  have hw : 0≤w := cutHSNorm_nonneg X
  by_cases h : w=0
  · have hx : X=0 := by
      apply (gaussianHSNormSq_eq_zero_iff X).mp
      rw [←cutHSNorm_sq,show cutHSNorm X=0 from h,zero_pow (by norm_num)]
    rw [hx,map_zero,map_zero,norm_zero]
    exact add_nonneg (mul_nonneg (cutHSNorm_nonneg _) ha) (by positivity)
  · let U : Matrix n n ℂ := ((w⁻¹:ℝ):ℂ) • X
    have hi : 0≤((w⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hw
    have hU : U.PosSemidef := hX.smul hi
    let r := U*U
    have hr : r.PosSemidef := by
      change (U*U).PosSemidef
      nth_rw 1 [←hU.isHermitian.eq]
      exact Matrix.posSemidef_conjTranspose_mul_self U
    have he : CFC.sqrt r=U := CFC.sqrt_unique (a:=r) (b:=U) rfl hU.nonneg
    have htr : r.trace=1 := by
      unfold r U
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
        show X*X=Xᴴ*X by rw [hX.isHermitian.eq],
        trace_conjTranspose_mul_eq_gaussianHSNormSq,←cutHSNorm_sq]
      change ((w⁻¹:ℝ):ℂ)*((w⁻¹:ℝ):ℂ)*(w^2:ℝ)=1
      have hc : (w:ℂ)≠0 := by exact_mod_cast h
      push_cast
      field_simp
    have hv : 0≤gaussianParentForm Q p U := gaussianParentForm_nonneg .. 
    have hEE : w^2*gaussianParentForm Q p U≤M := by
      unfold U
      rw [exterior_parent_energy_smul hQ p hp,←mul_assoc,←mul_pow,mul_inv_cancel₀ h,one_pow,one_mul]
      exact hE
    have hh := hlocal r hr htr
    rw [he] at hh
    have hY : (w:ℂ) • U=X := by
      unfold U
      rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]
    nth_rw 1 [←hY]
    rw [map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_left hh hw).trans
    rw [mul_add]
    exact add_le_add (le_refl (w*a)) (exterior_weighted_tilt_scalar hw hX₁ hη hC hv hEE)

set_option maxHeartbeats 1200000 in
theorem exterior_tfim_physical_heat_tilt_bound
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (A : EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B)))
      →L[ℂ] EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B))))
    (hA : ‖A‖≤1) (a η t : ℝ) (ha : 0≤a) (hη : 0<η) (hη₁ : η≤1) (ht : 0<t) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let P := exteriorDoubledHeatEuclidean hQ p t
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    let M := 1/(2*Real.exp 1*t)
    exteriorTiltVectorEnvelope hQ A a →
    ‖A.comp P‖≤2*a + 4*(Real.sqrt (Real.sqrt (2*η))+
      Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M))) := by
  intro e Q hQ p P C M hTilt
  let D := Real.sqrt (Real.sqrt (2*η))+
    Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M))
  have hD : 0≤D := by unfold D; positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (f:=A.comp P) (C:=2*a+4*D) (by positivity) ?_
  intro z hz
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv _).surjective z
  have hX : cutHSNorm X=1 := (exterior_gaussianVec_norm_eq_HS X).symm.trans hz
  let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) X
  have hP : P (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ Y :=
    exteriorDoubledHeatEuclidean_apply hQ p t X
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hn (j : B×Fin 3) : ‖p j‖≤1 := by
    change ‖exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)‖≤1
    rw [exteriorRegisterReindex_norm]
    exact norm_pauliProposals_spectral_le ..
  have hcap : gaussianParentForm Q p Y≤M := by
    have h := exterior_parent_energy_cap hQ p hp hn t ht X
    rw [hX,one_pow] at h
    exact h
  have hY : cutHSNorm Y^2≤1 := by
    have h := exterior_parent_heat_hs_contraction hQ p hp hn t ht.le X
    rwa [hX,one_pow] at h
  obtain ⟨V₁,V₂,V₃,V₄,h₁,h₂,h₃,h₄,hr,hHS,hE⟩ := exterior_doubled_four_positive_parts hQ p hp Y
  have hs := hHS.le.trans hY
  have hs₁ : cutHSNorm V₁≤1 := by
    have h : cutHSNorm V₁^2≤1 := by
      linarith only [hs,sq_nonneg (cutHSNorm V₂),
      sq_nonneg (cutHSNorm V₃),sq_nonneg (cutHSNorm V₄)]

    simpa only [Real.sqrt_one] using Real.le_sqrt_of_sq_le h
  have hs₂ : cutHSNorm V₂≤1 := by
    have h : cutHSNorm V₂^2≤1 := by
      linarith only [hs,sq_nonneg (cutHSNorm V₁),
      sq_nonneg (cutHSNorm V₃),sq_nonneg (cutHSNorm V₄)]

    simpa only [Real.sqrt_one] using Real.le_sqrt_of_sq_le h
  have hs₃ : cutHSNorm V₃≤1 := by
    have h : cutHSNorm V₃^2≤1 := by
      linarith only [hs,sq_nonneg (cutHSNorm V₁),
      sq_nonneg (cutHSNorm V₂),sq_nonneg (cutHSNorm V₄)]

    simpa only [Real.sqrt_one] using Real.le_sqrt_of_sq_le h
  have hs₄ : cutHSNorm V₄≤1 := by
    have h : cutHSNorm V₄^2≤1 := by
      linarith only [hs,sq_nonneg (cutHSNorm V₁),
      sq_nonneg (cutHSNorm V₂),sq_nonneg (cutHSNorm V₃)]

    simpa only [Real.sqrt_one] using Real.le_sqrt_of_sq_le h
  have hb := hE.trans hcap
  have hb₁ := gaussianParentForm_nonneg Q p V₁
  have hb₂ := gaussianParentForm_nonneg Q p V₂
  have hb₃ := gaussianParentForm_nonneg Q p V₃
  have hb₄ := gaussianParentForm_nonneg Q p V₄
  have hbound V (hV : V.PosSemidef) (hV₁ : cutHSNorm V≤1)
      (hVe : gaussianParentForm Q p V≤M) :
      ‖A (gaussianVectorizeEquiv _ V)‖≤cutHSNorm V*a+D := by
    apply exterior_unnormalized_tilt_vector hQ p hp A V hV hV₁ a η C M ha hη.le
      (Real.exp_nonneg _) hVe
    intro r hr htr
    exact exterior_tfim_tilt_vector_all_states L B bnd K g r hr htr A hA a η hη hη₁ hTilt
  have hh₁ := hbound V₁ h₁ hs₁ (by linarith only [hb,hb₂,hb₃,hb₄])
  have hh₂ := hbound V₂ h₂ hs₂ (by linarith only [hb,hb₁,hb₃,hb₄])
  have hh₃ := hbound V₃ h₃ hs₃ (by linarith only [hb,hb₁,hb₂,hb₄])
  have hh₄ := hbound V₄ h₄ hs₄ (by linarith only [hb,hb₁,hb₂,hb₃])
  let s := cutHSNorm V₁+cutHSNorm V₂+cutHSNorm V₃+cutHSNorm V₄
  have hs2 : s≤2 := by
    unfold s
    nlinarith only [hs,sq_nonneg (cutHSNorm V₁-cutHSNorm V₂),sq_nonneg (cutHSNorm V₁-cutHSNorm V₃),
      sq_nonneg (cutHSNorm V₁-cutHSNorm V₄),sq_nonneg (cutHSNorm V₂-cutHSNorm V₃),
      sq_nonneg (cutHSNorm V₂-cutHSNorm V₄),sq_nonneg (cutHSNorm V₃-cutHSNorm V₄)]
  have hsa := mul_le_mul_of_nonneg_right hs2 ha
  change ‖A (P (gaussianVectorizeEquiv _ X))‖≤_
  rw [hP,hr]
  simp only [map_add,map_sub,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
  unfold s at hsa
  nlinarith only [hh₁,hh₂,hh₃,hh₄,hsa]

end TFIMCKG
