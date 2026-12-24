module
public import TFIMCKG.EntropyPositiveLogSpectral

/-! A single neighborhood controls the resolvent on the entire compact
integration interval. This supplies all conditions of dominated Fréchet
differentiation for the actual positive log, with no assumed spectral floor
on the trial state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexOrder Interval RightActions

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entropyPositiveLog_joint_unit_and_norm {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X in 𝓝 A,∀u∈Icc (0:ℝ) 1,
      IsUnit (entropyPositiveLogDenom X u) ∧ ‖Ring.inverse (entropyPositiveLogDenom X u)‖≤C := by
  let R (X : Matrix n n ℂ) (u : ℝ) := Ring.inverse (entropyPositiveLogDenom X u)
  have hR : ContinuousOn (R A) (Icc (0:ℝ) 1) := by
    intro u hu
    obtain ⟨d,hd⟩ := entropyPositiveLog_denom_isUnit hA hu
    have hD : Continuous (entropyPositiveLogDenom A) := by unfold entropyPositiveLogDenom; fun_prop
    have hInv : ContinuousAt Ring.inverse (entropyPositiveLogDenom A u) :=
      hd ▸ NormedRing.inverse_continuousAt d
    exact (hInv.comp hD.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hR.norm
  let C := max M 0+1
  have hC : 0<C := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨C,hC,isCompact_Icc.eventually_forall_of_forall_eventually ?_⟩
  intro u hu
  let D (w : Matrix n n ℂ×ℝ) := entropyPositiveLogDenom w.1 w.2
  have hD : Continuous D := by unfold D entropyPositiveLogDenom; fun_prop
  have hu0 : IsUnit (D (A,u)) := entropyPositiveLog_denom_isUnit hA hu
  have hU : ∀ᶠ w : Matrix n n ℂ×ℝ in 𝓝 (A,u),IsUnit (D w) :=
    hD.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu0)
  have hRcont : ContinuousAt (fun w=>Ring.inverse (D w)) (A,u) := by
    obtain ⟨d,hd⟩ := hu0
    have hh : ContinuousAt Ring.inverse (D (A,u)) := hd ▸ NormedRing.inverse_continuousAt d
    exact hh.comp hD.continuousAt
  have hRlt : ‖R A u‖<C :=
    ((hM ⟨u,hu,rfl⟩).trans (le_max_left _ _)).trans_lt (by unfold C; linarith)
  have hT : ∀ᶠ w in 𝓝 (A,u),‖Ring.inverse (D w)‖<C :=
    hRcont.norm.tendsto.eventually (Iio_mem_nhds hRlt)
  filter_upwards [hU,hT] with w hw hwt
  exact ⟨hw,hwt.le⟩

theorem entropyPositiveLog_hasFDerivAt_integral {A : Matrix n n ℂ} (hA : A.PosDef) :
    HasFDerivAt (fun X=>∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrand X u)
      (∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrandD A u) A := by
  obtain ⟨C,hC,hev⟩ := entropyPositiveLog_joint_unit_and_norm hA
  let U : Set (Matrix n n ℂ) := { X | ∀u∈Icc (0:ℝ) 1,
    IsUnit (entropyPositiveLogDenom X u) ∧ ‖Ring.inverse (entropyPositiveLogDenom X u)‖≤C }
  have hU : U∈𝓝 A := hev
  have hR {X : Matrix n n ℂ} (hX : X∈U) :
      ContinuousOn (fun u=>Ring.inverse (entropyPositiveLogDenom X u)) (Icc (0:ℝ) 1) := by
    intro u hu
    obtain ⟨d,hd⟩ := (hX u hu).1
    have hD : Continuous (entropyPositiveLogDenom X) := by unfold entropyPositiveLogDenom; fun_prop
    have hh : ContinuousAt Ring.inverse (entropyPositiveLogDenom X u) :=
      hd ▸ NormedRing.inverse_continuousAt d
    exact (hh.comp hD.continuousAt).continuousWithinAt
  have hI {X : Matrix n n ℂ} (hX : X∈U) :
      IntervalIntegrable (entropyPositiveLogMatrixIntegrand X) volume 0 1 :=
    (continuousOn_const.mul (hR hX)).intervalIntegrable_of_Icc zero_le_one
  have hD {X : Matrix n n ℂ} (hX : X∈U) :
      AEStronglyMeasurable (entropyPositiveLogMatrixIntegrandD X) (volume.restrict (Ι (0:ℝ) 1)) := by
    let F := ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ)
    have hF := (F.continuous.comp_continuousOn (hR hX)).clm_apply (hR hX)
    have hf : ContinuousOn (entropyPositiveLogMatrixIntegrandD X) (Ι (0:ℝ) 1) :=
      hF.mono (fun y hy=>by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hy)
    exact hf.aestronglyMeasurable measurableSet_uIoc
  apply entropyPositiveLogMatrix_integral_hasFDerivAt A hU (C^2)
  · filter_upwards [hev] with X hX
    exact (intervalIntegrable_iff.mp (hI hX)).aestronglyMeasurable
  · exact hI (mem_of_mem_nhds hU)
  · exact hD (mem_of_mem_nhds hU)
  · exact fun X hX u hu=>(hX u hu).1
  · intro X hX u hu
    let R := Ring.inverse (entropyPositiveLogDenom X u)
    have hh : ‖R‖≤C := (hX u hu).2
    apply (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (Matrix n n ℂ) R R).trans
    rw [pow_two]
    exact mul_le_mul hh hh (norm_nonneg _) hC.le

/-- In a Hermitian slice, invertibility of the entire straight segment
to identity itself proves positivity, without a separate cone-openness
theorem or eigenvalue perturbation bound. -/
theorem entropyPositiveLog_posDef_of_unit_segment {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (hU : ∀u∈Icc (0:ℝ) 1,IsUnit (entropyPositiveLogDenom X u)) :
    X.PosDef := by
  apply hX.posDef_iff_eigenvalues_pos.mpr
  intro i
  by_contra! hi
  let a := hX.eigenvalues i
  let u := (1-a)⁻¹
  have ha : 0<1-a := by linarith only [hi]
  have hu : u∈Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr ha).le,inv_le_one_of_one_le₀ (by dsimp [a];linarith only [hi])⟩
  have h := hU u hu
  rw [←entropyPositiveLog_cfc_denom hX] at h
  have hn := (isUnit_cfc_iff _ _ (ha:=hX.isSelfAdjoint)).mp h a (hX.eigenvalues_mem_spectrum_real i)
  apply hn
  unfold u
  field_simp [ha.ne']; ring

/-- Differentiability of the actual CFC matrix logarithm along any smooth
Hermitian scene through a faithful point. This admits the actual projected
Ω² input while keeping the signed trace-entropy calculation independent. -/
theorem entropyPositiveLog_comp_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E→Matrix n n ℂ) (L : E→L[ℝ]Matrix n n ℂ) (x : E)
    (hX : HasFDerivAt X L x) (hPos : (X x).PosDef)
    (hH : ∀ᶠ y in 𝓝 x,(X y).IsHermitian) :
    HasFDerivAt (fun y=>cfc Real.log (X y))
      ((∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrandD (X x) u).comp L) x := by
  have h := (entropyPositiveLog_hasFDerivAt_integral hPos).comp x hX
  obtain ⟨C,_,hn⟩ := entropyPositiveLog_joint_unit_and_norm hPos
  apply h.congr_of_eventuallyEq
  filter_upwards [hH,hX.continuousAt.tendsto.eventually hn] with y hY hU
  exact entropyPositiveLog_cfc_eq_integral
    (entropyPositiveLog_posDef_of_unit_segment hY (fun u hu=>(hU u hu).1))

/-- Faithful Ω reference-square logarithm. The real projection can be
instantiated independently by the Hermitian-part CLM used in the entropy
functional. No assumption at all is imposed on the other (trial) matrix. -/
theorem entropyPositiveLog_projected_square_hasFDerivAt
    (P : Matrix n n ℂ→L[ℝ]Matrix n n ℂ)
    (hP : ∀ Y,(P Y).IsHermitian)
    (Ω : Matrix n n ℂ) (hΩ : (P Ω).PosDef) :
    let S := P Ω
    let L : Matrix n n ℂ→L[ℝ]Matrix n n ℂ := S • P + P <• S
    HasFDerivAt (fun Y : Matrix n n ℂ=>cfc Real.log (P Y*P Y))
      ((∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrandD (S*S) u).comp L) Ω := by
  intro S L
  have hS : (S*S).PosDef := by
    have h := Matrix.PosDef.conjTranspose_mul_self S hΩ.mulVec_injective
    rwa [(hP Ω).eq] at h
  have hL : HasFDerivAt (fun Y : Matrix n n ℂ=>P Y*P Y) L Ω :=
    P.hasFDerivAt.mul' P.hasFDerivAt
  have hHH (Y : Matrix n n ℂ) : (P Y*P Y).IsHermitian := by
    change (P Y*P Y)ᴴ=P Y*P Y
    rw [Matrix.conjTranspose_mul,(hP Y).eq]
  exact entropyPositiveLog_comp_hasFDerivAt _ L Ω hL hS (Eventually.of_forall hHH)

end TFIMCKG
