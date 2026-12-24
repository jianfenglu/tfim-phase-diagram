module
public import TFIMCKG.ExteriorTiltedNormalizedSourceBudget
public import TFIMCKG.AmplifiedFarFieldCut
public import TFIMCKG.DisorderedLPPLFlowEnvelope
public import TFIMCKG.TransportGibbsScreenCut
import all TFIMCKG.ExteriorFarTFIMHeatAndSource

/-! Physical multi-site source comparison for the tilted defect:
bounded crossing terms control the coherent filter, while one
centered Gibbs expectation is the only static input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators Kronecker
variable {L : ℕ}

/-- Convert the pre-existing exterior-tilt LPPL envelope to the actual
unreindexed Hamiltonian used in (6.6), on the same finite ball. -/
theorem exterior_tilted_centered_expectation_of_envelope
    (B : Finset (Site L)) {Q X : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian) (f : ℝ)
    (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (hFs : F∈spinCutAlgebra ((B:Set (Site L))ᶜ)) :
    let e := exteriorRegisterReindex (spinRegisterSplit B)
    exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ) (e X) f →
    |(((gibbsDensity (Q+F) (hQ.add hF)).matrix-(gibbsDensity Q hQ).matrix)*X).trace.re|≤f := by
  intro e hEnv
  rw [←spinEmbedExterior_range] at hFs
  obtain ⟨V,rfl⟩ := hFs
  have hV : e (spinEmbedExterior B V)=(1:SpinCutMatrix B)⊗ₖV := by
    ext i j
    rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hVh : ((1:SpinCutMatrix B)⊗ₖV).IsHermitian :=
    hV ▸ physicalEmbedding_hermitian e.toStarAlgHom hF
  let Q' := Q+spinEmbedExterior B V
  have hQ' : Q'.IsHermitian := hQ.add hF
  have hAdd : e Q'=e Q+(1:SpinCutMatrix B)⊗ₖV := by
    unfold Q'
    rw [map_add,hV]
  have hG : (gibbsDensity (e Q+((1:SpinCutMatrix B)⊗ₖV))
      ((physicalEmbedding_hermitian e.toStarAlgHom hQ).add hVh)).matrix =
      e (gibbsDensity Q' hQ').matrix := by
    have hh := exterior_reindex_gibbs_matrix (spinRegisterSplit B) hQ'
    let J' := e Q+((1:SpinCutMatrix B)⊗ₖV)
    change (partitionFunction J')⁻¹ • gibbsWeight J'=e (gibbsDensity Q' hQ').matrix
    change e Q'=J' at hAdd
    rw [←hAdd]
    exact hh
  have h := hEnv V hVh
  rw [hG,exterior_reindex_gibbs_matrix (spinRegisterSplit B) hQ,
    ←map_sub,←map_mul,exteriorRegisterReindex_trace] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem exterior_tilted_source_history_ball (b : Boundary) (K g : ℝ) (x : Site L)
    (r ℓ : ℕ) (hr : r≤ℓ)
    (W : Finset (Site L)) (hW : W⊆spinLightConeBall b x r)
    (A F : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (W:Set (Site L)))
    (hF : F.IsHermitian) (t : ℝ) :
    let B := spinLightConeBall b x ℓ
    F∈spinCutAlgebra ((B:Set (Site L))ᶜ) →
    let M := max |K| |g|
    let Q := hamiltonian L b K g+F
    let Hc := spinInteriorHamiltonian (bonds L b) B K g
    ‖heisenbergTime Q A t-heisenbergTime Hc A t‖≤
      ((2+10*(W.card:ℝ)*M)*‖A‖)*
        min 1 (Real.exp (-((ℓ:ℝ)-1-(r:ℝ))+(exteriorFarVelocity K g)*|t|)) := by
  intro B hFs M Q Hc
  let d (j : CutTermLabel L b) := (cutTermDistance x ℓ j:ℝ)-(r:ℝ)
  let v := 20*M*Real.exp 1
  let Δ := (ℓ:ℝ)-1-(r:ℝ)
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hAB : A∈spinCutAlgebra (B:Set (Site L)) := by
    apply exterior_spinCut_mono _ hA
    intro y hy
    apply (mem_spinLightConeBall_iff_dist b x y ℓ).mpr
    exact ((mem_spinLightConeBall_iff_dist b x y r).mp (hW hy)).trans_le hr
  have h₀ (j : CutTermLabel L b) (hj : ¬Disjoint (cutTermSupport j) W) : d j≤0 := by
    obtain ⟨z,hz,hzW⟩ := Finset.not_disjoint_iff.mp hj
    apply sub_nonpos.mpr
    have hd : cutTermDistance x ℓ j≤cutCappedDist L b x z ℓ := Finset.inf'_le _ hz
    exact_mod_cast (hd.trans (cutCappedDist_le_dist b x z ℓ)).trans
      ((mem_spinLightConeBall_iff_dist b x z r).mp (hW hzW)).le
  have hs (i j : CutTermLabel L b) (h : ¬Disjoint (cutTermSupport i) (cutTermSupport j)) :
      d i≤d j+1 := by
    have hD : (cutTermDistance x ℓ i:ℝ)≤(cutTermDistance x ℓ j:ℝ)+1 := by
      exact_mod_cast cutTermDistance_step x ℓ i j h
    unfold d
    linarith
  have hf : ∀j∈cutCrossingLabels b B,Δ≤d j := by
    intro j hj
    cases j with
    | inl y => exact False.elim (Finset.notMem_empty _ (Finset.inl_mem_disjSum.mp hj))
    | inr e =>
      have hh := cutTermDistance_ge_crossing b x ℓ e.2
        (Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp hj))
      apply sub_le_sub_right
      apply sub_le_iff_le_add.mpr
      exact_mod_cast hh
  have hdeg (j : CutTermLabel L b) : (Finset.univ.filter
      (fun i => j∈spinTouch (cutActiveLabels b B) cutTermSupport i)).card≤10 := by
    apply (Finset.card_le_card ?_).trans (card_cutTerm_overlap_le_ten j)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
  have hraw :
      ‖heisenbergTime Q A t-heisenbergTime Hc A t‖≤
        |t| * (5*(W.card:ℝ)*(2*M*‖A‖)*Real.exp (v*|t|-Δ)) := by
    let E := StarAlgHom.id ℂ (SpinCutMatrix (Site L))
    have hc (Z : SpinCutMatrix (Site L)) (hZ : Z∈spinCutAlgebra (B:Set (Site L))) :
        Commute F (E Z) :=
      commute_of_spinCutAlgebra_disjoint (disjoint_compl_left_iff.mpr le_rfl) hFs hZ
    apply tfim_tilted_realTimeCut_boundary b K g B E (fun _ _ h=>h) F hF hc A hAB t
    intro s hs'
    have h := spinComm_exp_lightCone_region (cutActiveLabels b B) cutTermSupport
      (cutTermMatrix K g) W A (cutTerm_mem_support K g) (cutTerm_isHermitian K g)
      hA M hM (cutTerm_norm_le K g) 10 hdeg d h₀
      (fun j k hj=>hs j k (Finset.mem_filter.mp hj).2) 1 zero_le_one s
      (cutCrossingLabels b B) Δ hf
    rw [activeHamiltonian_eq_interior, sum_cutCrossingLabels b B
      (fun X=>lightConeComm Hc X A s)] at h
    apply h.trans
    have hCnt : (((Finset.univ : Finset (CutTermLabel L b)).filter
        fun j=>¬Disjoint (cutTermSupport j) W).card:ℝ)≤5*(W.card:ℝ) := by
      exact_mod_cast tfim_incident_region_card b W
    have ht' : |s|≤|t| := by
      rcases mem_uIcc.mp hs' with ⟨a,b⟩|⟨a,b⟩
      · simpa only [abs_of_nonneg a,abs_of_nonneg (a.trans b)] using b
      · simpa only [abs_of_nonpos b,abs_of_nonpos (a.trans b)] using neg_le_neg a
    have hv : 0≤v := by unfold v; positivity
    norm_num only [Nat.cast_ofNat,one_mul] at *
    apply mul_le_mul (mul_le_mul_of_nonneg_right hCnt (by positivity))
    · apply Real.exp_le_exp.mpr
      apply sub_le_sub_right
      have h' := mul_le_mul_of_nonneg_left ht' hv
      convert h' using 1 <;> dsimp only [v] <;> ring
    · positivity
    · positivity
  let D := (2+10*(W.card:ℝ)*M)*‖A‖
  have hD : 0≤D := by unfold D; positivity
  have hQ : Q.IsHermitian := (hamiltonian_isHermitian L b K g).add hF
  have hHc : Hc.IsHermitian := isHermitian_spinInteriorHamiltonian ..
  have hD' : (5*(W.card:ℝ))*(2*M*‖A‖)≤D := by unfold D; linarith [norm_nonneg A]
  rw [mul_min_of_nonneg _ _ hD,mul_one]
  apply le_min
  · apply (norm_sub_le ..).trans
    rw [norm_heisenbergTime_spectral _ _ hQ,norm_heisenbergTime_spectral _ _ hHc]
    unfold D
    nlinarith only [hD',norm_nonneg A,mul_nonneg
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) hM) (norm_nonneg A)]
  · apply hraw.trans
    calc
      _ ≤ Real.exp |t| * (D*Real.exp (v*|t|-Δ)) :=
        mul_le_mul (by linarith only [Real.add_one_le_exp |t|])
          (mul_le_mul_of_nonneg_right hD' (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm,←Real.exp_add]
        congr 2
        unfold v Δ exteriorFarVelocity M
        ring

/-- Physical Lemma 5.6(ii) with its only non-dynamical input written
as one scalar expectation. The tilted and original screens share
the exact same reference cut. -/
theorem exterior_tilted_normalized_source_collar (b : Boundary) (K g : ℝ) (x : Site L)
    (r ℓ : ℕ) (hr : r≤ℓ)
    (W : Finset (Site L)) (hW : W⊆spinLightConeBall b x r)
    (A F : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (W:Set (Site L)))
    (hF : F.IsHermitian) (f : ℝ) :
    let B := spinLightConeBall b x ℓ
    F∈spinCutAlgebra ((B:Set (Site L))ᶜ) →
    let H := hamiltonian L b K g
    let hH := hamiltonian_isHermitian L b K g
    let hQ := hH.add hF
    let θ := exteriorFarVelocityFraction K g
    let κ := θ*exteriorFarVelocity K g
    |(((gibbsDensity (H+F) hQ).matrix-(gibbsDensity H hH).matrix)*A).trace.re|≤f →
    ‖exteriorNormalizedGibbsSource hQ A-exteriorNormalizedGibbsSource hH A‖≤
      (2*sechExpMoment κ)^2*
        (((2+10*(W.card:ℝ)*max |K| |g|)*‖A‖)*Real.exp (-θ*((ℓ:ℝ)-1-(r:ℝ))))+f/2 := by
  intro B hFs H hH hQ θ κ hbias
  let ν := exteriorFarVelocity K g
  let D := (2+10*(W.card:ℝ)*max |K| |g|)*‖A‖
  let Δ := (ℓ:ℝ)-1-(r:ℝ)
  let Hc := spinInteriorHamiltonian (bonds L b) B K g
  let hc := isHermitian_spinInteriorHamiltonian (bonds L b) B K g
  obtain ⟨hθ,hθ₁,hκ,hk⟩ := exterior_far_velocity_budget K g
  have hν : 0≤ν := by unfold ν exteriorFarVelocity; positivity
  have hD : 0≤D := by unfold D; positivity
  have hQ' := gibbsSourceScreen_cut_of_history hQ hc A A
    (x:=Δ) (D:=D) (ν:=ν) (θ:=θ) hD hν hθ hθ₁ hk
    (fun t=>exterior_tilted_source_history_ball b K g x r ℓ hr W hW A F hA hF t hFs)
  have hH' := gibbsSourceScreen_cut_of_history hH hc A A
    (x:=Δ) (D:=D) (ν:=ν) (θ:=θ) hD hν hθ hθ₁ hk
    (fun t=>by
      have hνeq : ν=1+20*(max |K| |g|)*Real.exp 1 := by
        unfold ν exteriorFarVelocity
        ring
      rw [hνeq]
      exact tfim_region_realTimeCut_ball L b K g x r ℓ hr W hW A hA t)
  have hNorm := norm_sub_le_norm_sub_add_norm_sub (gibbsSourceScreen (H+F) A)
    (gibbsSourceScreen Hc A) (gibbsSourceScreen H A)
  rw [norm_sub_rev (gibbsSourceScreen Hc A)] at hNorm
  apply (exterior_tilt_source_difference_bound hH hQ A).trans
  apply (add_le_add (div_le_div_of_nonneg_right (hNorm.trans (add_le_add hQ' hH')) (by norm_num))
    (div_le_div_of_nonneg_right hbias (by norm_num))).trans_eq
  unfold D Δ
  ring

end TFIMCKG
