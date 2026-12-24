module
public import TFIMCKG.ExteriorTiltedGapTensorAbsorption
public import TFIMCKG.ExteriorTiltedCubicProp64WithLR

/-! Feed the exact physical quadratic losses and the genuine transported
product number into the corrected global CKG absorption. The only input
is the *derived* local error coefficient for the actual reversed heat. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

theorem exterior_tilted_gap_physical_absorb :
    ∃ C : ℝ,0≤C ∧
    ∀ (L : ℕ) (b : Boundary) (K g : ℝ) (R : ℕ) (t : ℝ),0≤t →
    ∀ (U : ExteriorLROp (Site L)),star U*U=1 → U*star U=1 →
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
    let Ω₀ := exteriorTiltProductONB (Site L) (0:ExcConfig (Site L))
    let D i := U*exteriorTiltVacuumComplement i*star U
    let P i := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (spinLightConeBall b i R)) t
    let A i := exteriorTiltVacuumComplement i*(star U*P i*U)
    U Ω₀=Ω →
    ∀ ε : ℝ,0≤ε → C*ε≤1/2 →
    (∀ (i : Site L) (l : ℕ),∃ A₀,exteriorDoubledLocalCLM
      (spinLightConeBall b i l:Set (Site L)) A₀ ∧ ‖A i-A₀‖≤ε/(1+(l:ℝ))^4) →
    ∀Y : SpinCutMatrix (Site L),
      inner ℂ Ω (gaussianVectorizeEquiv _ Y)=0 →
      ‖gaussianVectorizeEquiv _ Y‖^2≤
        4*t*(((2*R+1)^2:ℕ):ℝ)*gaussianParentForm Q (pauliProposals L) Y := by
  obtain ⟨C,hC,hTensor⟩ := exterior_tilted_tensor_number_bound
  refine ⟨C,hC,?_⟩
  intro L b K g R t ht U hU hUs Q hQ Ω Ω₀ D P A hΩ ε hε hBudget hCut Y hY
  let n := exteriorTiltVacuumComplement (ι:=Site L)
  have hUapply (v : ExteriorSpinHilbert (Site L)) : star U (U v)=v := by
    have h := congrFun (congrArg DFunLike.coe hU) v
    exact h
  have hUstarapply (v : ExteriorSpinHilbert (Site L)) : U (star U v)=v := by
    have h := congrFun (congrArg DFunLike.coe hUs) v
    exact h
  have hUsIso (v : ExteriorSpinHilbert (Site L)) : ‖star U v‖=‖v‖ :=
    exterior_tilt_norm_of_unitary_apply (star U) v (by simpa only [star_star] using hUs)
  have hUNorm (v : ExteriorSpinHilbert (Site L)) : ‖U v‖=‖v‖ :=
    exterior_tilt_norm_of_unitary_apply U v hU
  have hN (i : Site L) (v : ExteriorSpinHilbert (Site L)) : ‖n i v‖≤‖v‖ :=
    ((n i).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (exterior_tilt_vacuum_complement_norm i) (norm_nonneg _)).trans_eq (one_mul _))
  have hD₀ (i : Site L) (v : ExteriorSpinHilbert (Site L)) : ‖D i v‖=‖n i (star U v)‖ := by
    change ‖U (n i (star U v))‖=_
    exact hUNorm _
  have hD (i : Site L) (v : ExteriorSpinHilbert (Site L)) : ‖D i v‖≤‖v‖ :=
    (hD₀ i v).trans_le ((hN i _).trans_eq (hUsIso _))
  have hPΩ (i : Site L) : P i Ω=Ω :=
    exterior_tfim_euclidean_heat_gibbs_fixed L b K g (spinLightConeBall b i R) t
  have hAΩ (i : Site L) : A i Ω₀=0 := by
    change n i (star U (P i (U Ω₀)))=0
    rw [hΩ,hPΩ,←hΩ,hUapply]
    change exteriorTiltVacuumComplement i (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L)))=0
    rw [exterior_tilt_product_onb_excited]
    simp
  have hAD (i : Site L) (v : ExteriorSpinHilbert (Site L)) :
      ‖A i (star U v)‖=‖D i (P i v)‖ := by
    rw [hD₀ i (P i v)]
    change ‖n i (star U (P i (U (star U v))))‖=_
    rw [hUstarapply]
  have hS (v : ExteriorSpinHilbert (Site L)) :
      (∑i,‖D i (P i v)‖^2)≤(1/4:ℝ)*(∑i,‖D i v‖^2) := by
    have hh := hTensor L b A ε hε hAΩ hCut (star U v)
    change (∑ i,‖A i (star U v)‖^2)≤(C*ε)^2*(∑ i,‖n i (star U v)‖^2) at hh
    simp_rw [hAD,←hD₀] at hh
    apply hh.trans
    have hq : (C*ε)^2≤(1/4:ℝ) := by
      have h := pow_le_pow_left₀ (mul_nonneg hC hε) hBudget 2
      nlinarith only [h]
    exact mul_le_mul_of_nonneg_right hq (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  let x := gaussianVectorizeEquiv _ Y
  let Ψ := gaussianVectorizeEquiv (SpinConfig (Site L))
  let Energy (v : ExteriorSpinHilbert (Site L)) := gaussianParentForm Q (pauliProposals L) (Ψ.symm v)
  have hLoss (v : ExteriorSpinHilbert (Site L)) :
      (∑i,‖v-P i v‖^2)≤t*(((2*R+1)^2:ℕ):ℝ)*Energy v := by
    obtain ⟨X,rfl⟩ := Ψ.surjective v
    unfold Energy
    rw [Ψ.symm_apply_apply]
    exact exterior_tilted_physical_local_heat_loss b K g R t ht X
  have hA := exterior_gap_absorb_filter_projection
    (fun i=>(D i).toLinearMap.toAddMonoidHom) (fun i=>(P i).toLinearMap.toAddMonoidHom)
      Energy t (((2*R+1)^2:ℕ):ℝ) ht hD hLoss hS x
  have hOrth : inner ℂ (gaussianVectorizeEquiv _ (gibbsSqrt
      (0:SpinCutMatrix (Site L)) Matrix.isHermitian_zero)) (star U x)=0 := by
    rw [←exterior_tilt_weyl_zero_gibbs,←ContinuousLinearMap.adjoint_inner_left]
    rw [←ContinuousLinearMap.star_eq_adjoint,star_star]
    change inner ℂ (U Ω₀) x=0
    rw [hΩ]
    exact hY
  have hn := exterior_tilt_number_controls_norm L (star U x) hOrth
  rw [hUsIso] at hn
  change ‖x‖^2≤∑ i,‖n i (star U x)‖^2 at hn
  simp_rw [←hD₀] at hn
  refine hn.trans (hA.trans_eq ?_)
  unfold Energy x Ψ
  rw [LinearEquiv.symm_apply_apply]

end TFIMCKG
