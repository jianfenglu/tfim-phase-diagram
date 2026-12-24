module
public import TFIMCKG.ExteriorContourReadout
public import TFIMCKG.ExteriorContourSpectrum

/-! Recover the actual modular mismatch at the center from the local
L² real-clock increment. This is the final real-time averaging step of
Lemma 4.3, separate from the strip multiplier itself. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_clock_average_to_point {w d e R : ℝ} (hw : 0<w) (hR : 0≤R)
    (g : ℝ→ℝ) (hg : ∀v,0≤g v)
    (hint : IntegrableOn (fun v=>g v^2) (Icc (-w) w))
    (hpoint : ∀v∈Icc (-w) w,d≤e+g v)
    (hbudget : (∫v in Icc (-w) w,g v^2)≤R) :
    d≤e+Real.sqrt (R/(2*w)) := by
  by_cases h : d≤e
  · linarith only [h,Real.sqrt_nonneg (R/(2*w))]
  have hs : 0<d-e := sub_pos.mpr (lt_of_not_ge h)
  let μ : Measure ℝ := volume.restrict (Icc (-w) w)
  have hi : (∫v in Icc (-w) w,(d-e)^2)≤(∫v in Icc (-w) w,g v^2) := by
    exact integral_mono_ae (integrable_const _) hint (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with v hv
      exact pow_le_pow_left₀ hs.le (by linarith only [hpoint v hv]) 2)
  have hval : (∫v in Icc (-w) w,(d-e)^2)= (2*w)*(d-e)^2 := by
    rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤w-(-w))]
    ring
  rw [hval] at hi
  have hd : (d-e)^2≤R/(2*w) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hi.trans hbudget)
  have h' := (sq_le_sq₀ hs.le (Real.sqrt_nonneg _)).mp
    (show (d-e)^2≤(Real.sqrt (R/(2*w)))^2 by rw [Real.sq_sqrt (by positivity)];exact hd)
  linarith only [h']

theorem exterior_weighted_mismatch_readout (Q X : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (t : ℝ) :
    let D := matrixLog r.matrix r.posDef
    let W := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) t *
      exteriorHamiltonianUnitary Q hQ t
    cutHSNorm ((heisenbergTime Q X t-heisenbergTime D X (-t))*CFC.sqrt r.matrix) =
      cutHSNorm (((W:Matrix n n ℂ)*X*(W:Matrix n n ℂ)ᴴ-X)*CFC.sqrt r.matrix) := by
  intro D W
  let U := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) t
  let V := exteriorHamiltonianUnitary Q hQ t
  have hL : (U:Matrix n n ℂ)=NormedSpace.exp ((Complex.I*(t:ℂ)) • D) := rfl
  have hR : (U:Matrix n n ℂ)ᴴ=NormedSpace.exp ((-Complex.I*(t:ℂ)) • D) :=
    exteriorHamiltonianUnitary_star D (matrixLog_isHermitian _ _) t
  have hW : (W:Matrix n n ℂ)=(U:Matrix n n ℂ)*(V:Matrix n n ℂ) := rfl
  have hWc : (W:Matrix n n ℂ)ᴴ=(V:Matrix n n ℂ)ᴴ*(U:Matrix n n ℂ)ᴴ := by rw [hW,Matrix.conjTranspose_mul]
  have hQX : heisenbergTime Q X t=(V:Matrix n n ℂ)*X*(V:Matrix n n ℂ)ᴴ := by
    unfold heisenbergTime
    rw [exteriorHamiltonianUnitary_star Q hQ t]
    rfl
  have hDX : heisenbergTime D X (-t)=(U:Matrix n n ℂ)ᴴ*X*(U:Matrix n n ℂ) := by
    unfold heisenbergTime
    rw [hR,hL]
    push_cast
    congr 2 <;> ring
  let Y := CFC.sqrt r.matrix
  have hU₁ : (U:Matrix n n ℂ)*(U:Matrix n n ℂ)ᴴ=1 := Unitary.coe_mul_star_self U
  have hU₂ : (U:Matrix n n ℂ)ᴴ*(U:Matrix n n ℂ)=1 := Unitary.coe_star_mul_self U
  have hY : (U:Matrix n n ℂ)ᴴ*Y=Y*(U:Matrix n n ℂ)ᴴ := by
    rw [hR]
    exact (exterior_state_modular_commutes_sqrt r (-Complex.I*(t:ℂ))).eq.symm
  rw [←cutHSNorm_unitary_conjugation U ((heisenbergTime Q X t-heisenbergTime D X (-t))*Y),
    hQX,hDX,hWc,hW]
  have he : (U:Matrix n n ℂ)*((((V:Matrix n n ℂ)*X*(V:Matrix n n ℂ)ᴴ)-
      (U:Matrix n n ℂ)ᴴ*X*(U:Matrix n n ℂ))*Y)*(U:Matrix n n ℂ)ᴴ =
      ((((U:Matrix n n ℂ)*(V:Matrix n n ℂ))*X*((V:Matrix n n ℂ)ᴴ*(U:Matrix n n ℂ)ᴴ))-X)*Y := by
    rw [show (U:Matrix n n ℂ)*(((V:Matrix n n ℂ)*X*(V:Matrix n n ℂ)ᴴ-
        (U:Matrix n n ℂ)ᴴ*X*(U:Matrix n n ℂ))*Y)*(U:Matrix n n ℂ)ᴴ =
      ((U:Matrix n n ℂ)*(V:Matrix n n ℂ)*X*(V:Matrix n n ℂ)ᴴ)*(Y*(U:Matrix n n ℂ)ᴴ)-
        ((U:Matrix n n ℂ)*(U:Matrix n n ℂ)ᴴ)*X*
          ((U:Matrix n n ℂ)*(Y*(U:Matrix n n ℂ)ᴴ)) by noncomm_ring,←hY,←mul_assoc (U:Matrix n n ℂ),hU₁,one_mul,one_mul]
    noncomm_ring
  exact congrArg cutHSNorm he

theorem exterior_cutHSNorm_add (X Y : Matrix n n ℂ) : cutHSNorm (X+Y)≤cutHSNorm X+cutHSNorm Y := by
  open scoped Matrix.Norms.Frobenius in exact norm_add_le _ _

theorem exterior_cutHSNorm_continuous : Continuous (cutHSNorm (n:=n)) := by
  open scoped Matrix.Norms.Frobenius in exact continuous_norm

theorem exterior_mismatch_local_clock_extraction (Q X A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (t : ℝ) {w e R : ℝ} (hw : 0<w) (he : 0≤e) (hR : 0≤R)
    (happrox : ∀v∈Icc (-w) w,‖heisenbergTime Q A v-X‖≤e)
    (hbudget : (∫v in Icc (-w) w,
        (cutHSNorm (exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v))^2)≤R) :
    cutHSNorm ((heisenbergTime Q X t-heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix)
      ≤2*e+Real.sqrt (R/(2*w)) := by
  let D := matrixLog r.matrix r.posDef
  let Y := CFC.sqrt r.matrix
  let W := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) t *
      exteriorHamiltonianUnitary Q hQ t
  let M := (W:Matrix n n ℂ)
  let F (V : Matrix n n ℂ) := (M*V*Mᴴ-V)*Y
  let g (v : ℝ) := cutHSNorm (exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v)
  rw [exterior_weighted_mismatch_readout Q X hQ r t]
  change cutHSNorm (F X) ≤ _
  refine exterior_clock_average_to_point hw hR g (fun _=>cutHSNorm_nonneg _) ?_ ?_ hbudget
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    have hc : Continuous (fun v:ℝ => exteriorContourSignal Q A r ((v+t:ℝ):ℂ) - exteriorContourSignal Q A r v) := by
      simp_rw [exterior_contour_finite_exponential hQ A r]
      fun_prop
    exact (exterior_cutHSNorm_continuous.comp hc).pow 2
  · intro v hv
    let Z := heisenbergTime Q A v
    have hnW : ‖M‖=1 := CStarRing.norm_coe_unitary W
    have hnWc : ‖Mᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,hnW]
    have h1 : ‖X-Z‖≤e := by rw [norm_sub_rev];exact happrox v hv
    have h2 : ‖M*(X-Z)*Mᴴ‖≤e := by
      have hh := norm_mul_le M (X-Z)
      rw [hnW,one_mul] at hh
      have hhc := norm_mul_le (M*(X-Z)) Mᴴ
      rw [hnWc,mul_one] at hhc
      exact hhc.trans (hh.trans h1)
    have h3 : cutHSNorm (F (X-Z))≤2*e := by
      have hh := cutHSNorm_mul_left (M*(X-Z)*Mᴴ-(X-Z)) Y
      rw [exterior_faithful_sqrt_hs,mul_one] at hh
      exact hh.trans ((norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq (by ring)))
    have h4 : g v=cutHSNorm (F Z) := by
      dsimp [g,F,M,Z]
      rw [exteriorContourSignal_real_increment Q A hQ r,cutHSNorm_unitary_conjugation]
    have hx : F X=F (X-Z)+F Z := by dsimp [F];noncomm_ring
    rw [hx, h4]
    exact (exterior_cutHSNorm_add _ _).trans (add_le_add_left h3 _)

end TFIMCKG
