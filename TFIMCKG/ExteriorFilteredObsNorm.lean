module
public import TFIMCKG.ExteriorNormalizedHeatTest
public import TFIMCKG.ExteriorHeatVectorCoords
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Operator-norm form of Corollary 4.7(ii), for the literal
left/right multiplication compressed by the physical Gaussian heat. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n j m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j] [Fintype m] [DecidableEq m]

def exteriorMultiplier (left : Bool) (O : Matrix n n ℂ) :
    EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n) :=
  let v := (gaussianVectorizeEquiv n).toContinuousLinearEquiv.toLinearEquiv
  (v.toLinearMap.comp ((if left then LinearMap.mulLeft ℂ O else LinearMap.mulRight ℂ O).comp
    v.symm.toLinearMap)).toContinuousLinearMap

theorem exteriorMultiplier_apply (left : Bool) (O Y : Matrix n n ℂ) :
    exteriorMultiplier left O (gaussianVectorizeEquiv n Y) =
      gaussianVectorizeEquiv n (if left then O*Y else Y*O) := by
  unfold exteriorMultiplier
  cases left <;> simp

theorem exteriorMultiplier_symmetric (left : Bool) {O : Matrix n n ℂ} (hO : O.IsHermitian) :
    (exteriorMultiplier left O).toLinearMap.IsSymmetric := by
  intro x y
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective y
  change inner ℂ (exteriorMultiplier left O (gaussianVectorizeEquiv n X)) (gaussianVectorizeEquiv n Y) =
    inner ℂ (gaussianVectorizeEquiv n X) (exteriorMultiplier left O (gaussianVectorizeEquiv n Y))
  rw [exteriorMultiplier_apply,exteriorMultiplier_apply,gaussianVectorize_inner,gaussianVectorize_inner]
  cases left
  · simp only [Bool.false_eq_true,ite_false,gaussianHSPairing,Matrix.conjTranspose_mul,hO.eq]
    rw [mul_assoc O,Matrix.trace_mul_comm O,mul_assoc]
  · simp only [ite_true,gaussianHSPairing,Matrix.conjTranspose_mul,hO.eq,mul_assoc]

omit [DecidableEq m] in
theorem exterior_symmetric_norm_le_of_unit_form
    (F : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) (hF : F.toLinearMap.IsSymmetric)
    (b : ℝ) (hb : 0≤b) (h : ∀ x, ‖x‖=1 → |(inner ℂ x (F x)).re|≤b) : ‖F‖≤b := by
  rw [F.norm_eq_iSup_rayleighQuotient hF]
  refine ciSup_le fun x=>?_
  by_cases hx : x=0
  · simpa [hx,ContinuousLinearMap.rayleighQuotient] using hb
  · have hnx : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
    let c : ℂ := (‖x‖⁻¹:ℝ)
    have hc : c≠0 := by
      unfold c
      exact_mod_cast inv_ne_zero hnx
    have hu : ‖c • x‖=1 := by
      rw [norm_smul]
      unfold c
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hnx]
    rw [←F.rayleigh_smul x hc]
    have hh := h (c • x) hu
    unfold ContinuousLinearMap.rayleighQuotient
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,hu,one_pow,div_one]
    have he := hF (c • x) (c • x)
    change inner ℂ (F (c • x)) (c • x) = inner ℂ (c • x) (F (c • x)) at he
    rw [he]
    exact hh

theorem exterior_centered_sandwich_quadratic (left : Bool)
    (P : EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n))
    (hP : P.toLinearMap.IsSymmetric) (O S X Y : Matrix n n ℂ)
    (hPY : P (gaussianVectorizeEquiv n X)=gaussianVectorizeEquiv n Y) :
    let w := cutHSNorm Y^2
    let c := (S*O).trace.re
    let V := exteriorMultiplier left (O-(c:ℂ) • (1 : Matrix n n ℂ))
    let F := P.comp (V.comp P)
    let x := gaussianVectorizeEquiv n X
    (inner ℂ x (F x)).re=(( (if left then Y*Yᴴ else Yᴴ*Y) -(w:ℂ) • S)*O).trace.re := by
  intro w c V F x
  let Z := O-(c:ℂ) • (1 : Matrix n n ℂ)
  have hS := hP x (V (P x))
  change inner ℂ (P x) (V (P x)) = inner ℂ x (F x) at hS
  rw [←hS]
  change (inner ℂ (P (gaussianVectorizeEquiv n X)) (exteriorMultiplier left Z (P (gaussianVectorizeEquiv n X)))).re=_
  rw [hPY,exteriorMultiplier_apply,gaussianVectorize_inner]
  have ht : (Yᴴ*Y).trace=(w:ℂ) := by
    rw [trace_conjTranspose_mul_eq_gaussianHSNormSq]
    change (gaussianHSNormSq Y:ℂ)=((cutHSNorm Y^2:ℝ):ℂ)
    rw [cutHSNorm_sq]
  simp only [gaussianHSPairing]
  have hc : (((c:ℂ)*((w:ℂ)))).re = w*c := by
    rw [←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  cases left
  · simp only [Bool.false_eq_true,ite_false]
    unfold Z
    rw [mul_sub,Matrix.mul_smul,Matrix.mul_one,mul_sub,Matrix.mul_smul,Matrix.trace_sub,
      Matrix.trace_smul,ht,smul_eq_mul,Complex.sub_re,hc,←mul_assoc,
      sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.re_ofReal_mul]
  · simp only [ite_true]
    unfold Z
    rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,mul_sub,Matrix.mul_smul,Matrix.trace_sub,
      Matrix.trace_smul,ht,smul_eq_mul,Complex.sub_re,hc,
      ←mul_assoc Yᴴ,Matrix.trace_mul_comm (Yᴴ*O) Y,←mul_assoc Y Yᴴ O,
      sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.re_ofReal_mul]

set_option maxHeartbeats 1000000 in
theorem exterior_tfim_filtered_observable_norm
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ) (left : Bool)
    (O : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hO : O.IsHermitian) (hOn : ‖O‖≤1) (f η t : ℝ) (hf : 0≤f)
    (hη : 0<η) (hη₁ : η≤1) (ht : 0<t) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let σ := (gibbsDensity Q hQ).matrix
    let c := (σ*O).trace.re
    let V := exteriorMultiplier left (O-(c:ℂ) • 1)
    let P := exteriorDoubledHeatEuclidean hQ p t
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    exteriorTiltTestEnvelope Q hQ O f →
    ‖P.comp (V.comp P)‖≤f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt (1/(Real.exp 1*t))) := by
  intro e Q hQ p σ c V P C hTilt
  let D := f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt (1/(Real.exp 1*t)))
  have hD : 0≤D := by unfold D; positivity
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hn (j : B×Fin 3) : ‖p j‖≤1 := by
    change ‖exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)‖≤1
    rw [exteriorRegisterReindex_norm]
    exact norm_pauliProposals_spectral_le ..
  have hP : P.toLinearMap.IsSymmetric := exteriorDoubledHeatEuclidean_symmetric hQ p hp hn t
  have hc : IsSelfAdjoint (c:ℂ) := by change star (c:ℂ)=(c:ℂ); simp
  have hV : V.toLinearMap.IsSymmetric :=
    exteriorMultiplier_symmetric left (hO.sub (Matrix.isHermitian_one.smul hc))
  let F := P.comp (V.comp P)
  have hF : F.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (P (V (P x))) y=inner ℂ x (P (V (P y)))
    change ∀ a b, inner ℂ (P a) b=inner ℂ a (P b) at hP
    change ∀ a b, inner ℂ (V a) b=inner ℂ a (V b) at hV
    rw [hP (V (P x)) y,hV (P x) (P y),hP x (V (P y))]
  refine exterior_symmetric_norm_le_of_unit_form F hF D hD ?_
  intro x hx
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv _).surjective x
  have hx2 : cutHSNorm X^2≤1 := by
    rw [cutHSNorm_sq,←gaussianVectorize_norm_sq,hx,one_pow]
  let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) X
  have hPY : P (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ Y :=
    exteriorDoubledHeatEuclidean_apply hQ p t X
  have hQf := exterior_centered_sandwich_quadratic left P hP O σ X Y hPY
  change (inner ℂ (gaussianVectorizeEquiv _ X) (F (gaussianVectorizeEquiv _ X))).re=_ at hQf
  rw [hQf]
  have h := exterior_tfim_heat_quadratic_bound L B bnd K g O X hOn hx2 f η t hf hη hη₁ ht hTilt
  cases left
  · exact h.2
  · exact h.1

end TFIMCKG
