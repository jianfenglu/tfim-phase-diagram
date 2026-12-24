module
public import TFIMCKG.ExteriorRegionalOriginalAbsorption
public import TFIMCKG.ExteriorRegionalOriginalRelaxation
public import TFIMCKG.EntropyFlowResidualTracks
public import TFIMCKG.DisorderedManuscriptFlow

/-! The actual supplier adapter for the two physical hypotheses consumed
by the manuscript's entropy V construction. It does not change the
generator, the centering, the copied derivative sources, or their path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem exterior_regional_center_as_semigroup {n j : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (t : ℝ) (ht : 0≤t) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let σ := gibbsDensity Q hQ
    gaussianRegionalSemigroupCP hQ p hp t ht (entropyFlowCenter hQ X)=
      NormedSpace.exp (t • G) X-((X*σ.matrix).trace) • (1:Matrix n n ℂ) := by
  intro G σ
  have hm := exterior_regional_hermitian_trace_pair_real hX σ.posDef.isHermitian
  rw [Matrix.trace_mul_comm X σ.matrix] at hm
  unfold entropyFlowCenter
  rw [map_sub,map_smul,gaussianRegionalSemigroupCP_unital,hm,Matrix.trace_mul_comm]
  rfl

private theorem exterior_regional_center_real_smul {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (s : ℝ) (X : Matrix n n ℂ) :
    entropyFlowCenter hQ ((s:ℂ) • X)=(s:ℂ) • entropyFlowCenter hQ X := by
  unfold entropyFlowCenter
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.ofReal_mul,smul_sub,smul_smul]

private theorem exterior_regional_absorption_unamplify {L : ℕ} (b : Boundary) (K g A : ℝ)
    (x : Site L) (r₀ j k : ℕ) (d : ℝ) :
    let R := regionalExpansionScale r₀
    let F := NormedSpace.exp (Real.exp (A*(1+(R k:ℝ))^4) •
      exteriorRegionalActualEnd (a:=PUnit) b K g (spinLightConeBall b x (R k)))
    let G := NormedSpace.exp (Real.exp (A*(1+(R j:ℝ))^4) •
      exteriorRegionalActualEnd (a:=PUnit) b K g (spinLightConeBall b x (R j)))
    ‖G*F-G‖≤d →
    ∀ Y,‖regionalResidualChannel b K g A x r₀ j (regionalResidualChannel b K g A x r₀ k Y)-
      regionalResidualChannel b K g A x r₀ j Y‖≤d*‖Y‖ := by
  intro R F G h Y
  let J := physicalIdleEmbedding (n:=SpinConfig (Site L)) (m:=PUnit)
  let T (i : ℕ) := regionalResidualChannel b K g A x r₀ i
  have hJ : Function.Injective J := physicalIdleEmbedding_injective
  have hnorm (Z : SpinCutMatrix (Site L)) : ‖J Z‖=‖Z‖ :=
    NonUnitalStarAlgHom.norm_map J hJ Z
  have hNat (i : ℕ) (Z : SpinCutMatrix (Site L)) :
      J (T i Z)=NormedSpace.exp (Real.exp (A*(1+(R i:ℝ))^4) •
        exteriorRegionalActualEnd (a:=PUnit) b K g (spinLightConeBall b x (R i))) (J Z) :=
    physicalEmbedding_gaussianHeisenbergEvolution J hJ (hamiltonian_isHermitian L b K g)
      (exteriorTFIMRegionalProposal L (spinLightConeBall b x (R i)))
      (fun _=>pauliProposals_isHermitian L _) _ Z
  change ‖T j (T k Y)-T j Y‖≤_
  rw [←hnorm (T j (T k Y)-T j Y),map_sub,hNat j (T k Y),hNat k Y,hNat j Y,←hnorm Y]
  exact ((G*F-G).le_opNorm (J Y)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem exterior_regional_unit_rescaling {L : ℕ} (b : Boundary) (K g A : ℝ)
    (x : Site L) (r₀ j : ℕ) (X : SpinCutMatrix (Site L)) (hX : X.IsHermitian)
    (hX₁ : ‖X‖≤1) (d : ℝ) (hd : 0≤d)
    (h : ∀ O : SpinCutMatrix (Site L), O.IsHermitian →
      O∈spinCutAlgebra (spinLightConeBall b x 2:Set (Site L)) → ‖O‖=1 →
      ‖regionalResidualChannel b K g A x r₀ j (entropyFlowCenter (hamiltonian_isHermitian L b K g) O)‖≤d)
    (hSup : X∈spinCutAlgebra (spinLightConeBall b x 2:Set (Site L))) :
    ‖regionalResidualChannel b K g A x r₀ j (entropyFlowCenter (hamiltonian_isHermitian L b K g) X)‖≤d := by
  by_cases h0 : X=0
  · simpa [h0,entropyFlowCenter] using hd
  have hPos : 0<‖X‖ := norm_pos_iff.mpr h0
  let r := ‖X‖
  let O := ((r⁻¹:ℝ):ℂ) • X
  have hO : O.IsHermitian := hX.smul (by simp [IsSelfAdjoint])
  have hS : O∈spinCutAlgebra (spinLightConeBall b x 2:Set (Site L)) :=
    (spinCutAlgebra _).smul_mem hSup _
  have hN : ‖O‖=1 := by
    unfold O
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hPos.le),
      inv_mul_cancel₀ hPos.ne']
  have hE : (r:ℂ) • O=X := by
    unfold O
    rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ hPos.ne',Complex.ofReal_one,one_smul]
  have hB := mul_le_mul_of_nonneg_left (h O hO hS hN) hPos.le
  rw [←hE,exterior_regional_center_real_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hPos.le]
  exact hB.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX₁ hd)

set_option maxHeartbeats 900000 in
theorem exterior_regional_manuscript_actual_V_suppliers {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ m r₀ : ℕ,0<m ∧ 4≤r₀ ∧ ∃ A c D E : ℝ,0≤A ∧ 0<c ∧ 0≤D ∧ 0≤E ∧
    ∀ (L : ℕ) (b : Boundary),
    let Kp := disorderedManuscriptK K
    let gp := disorderedManuscriptG g
    let i := disorderedManuscriptSourceAnchor (N:=L) (b:=b) m
    let X := disorderedManuscriptSource (N:=L) (b:=b) K g m
    let R := regionalExpansionScale r₀
    let Φ x s j := regionalResidualChannel b (Kp s) (gp s) A (i x) r₀ j
    (∀ x s,s∈Icc (0:ℝ) 1 → ∀j,
      ‖Φ x s j (entropyFlowCenter (hamiltonian_isHermitian L b (Kp s) (gp s)) (X x s))‖≤
        D*Real.exp (-c*(R j:ℝ))) ∧
    (∀ x s,s∈Icc (0:ℝ) 1 → ∀j k,k<j → ∀ Y,
      ‖Φ x s j (Φ x s k Y)-Φ x s j Y‖≤E*Real.exp (-c*(R j:ℝ))*‖Y‖) := by
  obtain ⟨m,hm,hmK,hmg⟩ := disorderedManuscriptSource_copy_choice K g
  obtain ⟨k,hk,hceil⟩ := disorderedManuscript_heatCeiling K g
  obtain ⟨F,α,hF,hα,hLPPL⟩ := disorderedManuscriptPathLPPL hK hg hC hξ hBG hDSS 2 (by decide)
  let M := max K g
  let A := 200*k+20
  have hM : 0≤M := hK.trans (le_max_left ..)
  have hA : 0≤A := by unfold A; positivity
  have hvar (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      exteriorVarFinalConstant (disorderedManuscriptK K s) (disorderedManuscriptG g s)≤k := by
    let p := exteriorVarFinalConstant (disorderedManuscriptK K s) (disorderedManuscriptG g s)
    let q := exteriorClockLocalExponent (disorderedManuscriptK K s) (disorderedManuscriptG g s)
    have h := hceil s hs
    change 50*max 0 (max p q)+4≤k at h
    linarith only [h,le_max_left p q,le_max_right (0:ℝ) (max p q),le_max_left (0:ℝ) (max p q)]
  obtain ⟨c₁,D,hc₁,hD,hMix⟩ := exterior_regional_original_relaxation_scalar M k A F α hM hk le_rfl hF hα
  obtain ⟨c₂,E,N,hc₂,hE,hN,hAbs⟩ := exterior_regional_original_nested_absorption.{0} M k A hM hk le_rfl
  let r₀ := max 4 N
  let c := min c₁ c₂
  refine ⟨m,r₀,hm,le_max_left ..,A,c,D,E,hA,lt_min hc₁ hc₂,hD,hE,?_⟩
  intro L b Kp gp i X R Φ
  have hr₀ : N≤r₀ := le_max_right .. 
  have hr₂ : 2≤r₀ := (by decide : 2≤4).trans (le_max_left ..)
  have hRj (j : ℕ) : 4≤R j := (le_max_left ..).trans ((regionalExpansionScale_strictMono r₀ hr₂).monotone (Nat.zero_le j))
  have hcenter (x : Site L) (j : ℕ) : x∈spinLightConeBall b x (R j/2) :=
    mem_spinLightConeBall_center b x (by have h := hRj j; omega)
  constructor
  · intro x s hs j
    have hKg := disorderedManuscript_parametersBound K g hK hg.le s hs
    have hXn := disorderedManuscriptSource_norm K g hK hg.le m hm hmK hmg x s hs
    have hsup := disorderedManuscriptSource_support K g m x s
    have hX := disorderedManuscriptSource_hermitian K g m x s
    have hdec : Real.exp (-c₁*(R j:ℝ))≤Real.exp (-c*(R j:ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg (α:=ℝ) (R j))])
    apply le_trans _ (mul_le_mul_of_nonneg_left hdec hD)
    apply exterior_regional_unit_rescaling b (Kp s) (gp s) A (i x) r₀ j (X x s) hX hXn _ (by positivity) _ hsup
    intro O hOh hOs hOn
    have hLocal := hLPPL L b (q:=PUnit) (fun _=>i x) (fun _ _=>O)
      (fun _ _ _=>hOs) (fun _ _ _=>hOn.le) s hs PUnit.unit
    let t := Real.exp (A*(1+(R j:ℝ))^4)
    have hb := hMix (Kp s) (gp s) hKg (hvar s hs) L b (i x) (i x) 2 (R j)
      (by decide) (hRj j) (hcenter (i x) j) O hOh hOn hLocal t le_rfl
    let hQ := hamiltonian_isHermitian L b (Kp s) (gp s)
    let p := exteriorTFIMRegionalProposal L (spinLightConeBall b (i x) (R j))
    have hp (a : (spinLightConeBall b (i x) (R j))×Fin 3) : (p a).IsHermitian :=
      pauliProposals_isHermitian L (a.1.1,a.2)
    change ‖gaussianRegionalSemigroupCP hQ p hp t (Real.exp_pos _).le (entropyFlowCenter hQ O)‖≤_
    rw [exterior_regional_center_as_semigroup hQ p hp t (Real.exp_pos _).le O hOh]
    exact hb
  · intro x s hs j j₀ hj Y
    have hKg := disorderedManuscript_parametersBound K g hK hg.le s hs
    have hb := hAbs (Kp s) (gp s) hKg (hvar s hs) r₀ hr₀ j j₀ hj L b (i x) (a:=PUnit)
    have h := exterior_regional_absorption_unamplify b (Kp s) (gp s) A (i x) r₀ j j₀ _ hb Y
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg (α:=ℝ) (R j))])) hE

end TFIMCKG
