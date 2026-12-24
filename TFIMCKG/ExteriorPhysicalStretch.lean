module
public import TFIMCKG.ExteriorCommonClockLocalCut
public import TFIMCKG.ExteriorTransportExponentialTerms
public import TFIMCKG.ExteriorTransportStretchScalar
public import TFIMCKG.ExteriorCanonicalQuarticPrefix

/-! Genuine stretched-exponential local approximants for the entire
physical purification transport series. Only the actual-tilt LPPL
envelope (fed to the already verified source estimate) is supplied. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1800000 in
theorem exterior_tfim_transport_stretched_cut (M k F a : ℝ) (hM : 0≤M)
    (hk₀ : 0≤k) (hF : 0≤F) (ha : 0<a)
    (R₀ : ℕ) (hR₀ : 0<R₀) :
    ∃ C c D : ℝ, 0<C ∧ 0<c ∧ ∃ hD : 2≤D, ∀ (K g : ℝ), max |K| |g|≤M → exteriorThermalHeatRate K g≤k →
      ∀ (L : ℕ) (b : Boundary) (i : Site L)
      (X : SpinCutMatrix (Site L)) (_hXH : X.IsHermitian)
      (_hX : X∈spinCutAlgebra (spinLightConeBall b i R₀ : Set _)) (_hXn : ‖X‖≤1)
      (ℓ : ℕ),
      let r := exteriorDyadicRadius R₀
      let B j := spinLightConeBall b i (r j)
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let e j := exteriorRegisterReindex (spinRegisterSplit (B j))
      let hQ' j := physicalEmbedding_hermitian (e j).toStarAlgHom hQ
      let t j := Real.exp (k*(1+(r j:ℝ))^4)
      let S := exteriorNormalizedGibbsSource hQ X
      let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
      (∀ j, exteriorTiltTestEnvelope ((e j) Q) (hQ' j) ((e j) X) (F*Real.exp (-a*(r j:ℝ)))) →
      let V := exteriorPhysicalQuarticCutApprox L b K g k i R₀ hR₀ D
        ((show (1:ℝ)≤2 by norm_num).trans hD) ℓ X
      exteriorDoubledLocalCLM (spinLightConeBall b i ℓ : Set (Site L)) V ∧
        ‖(∑' j,purificationTransportTerm S P j)-V‖≤
          C*Real.exp (-c*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))) := by
  obtain ⟨H,d,hH,hd,hCut⟩ := exterior_tfim_common_clock_transport_term_cut M hM
  let w := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+w)
  have hθ : 0<θ := by unfold θ w; positivity
  let B₀ := (2*sechExpMoment (θ*w))^2*(2+10*((2*R₀+1:ℕ):ℝ)^2*M)
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  let D := max 2 (2*(k+d)/d)
  have hD : 2≤D := le_max_left ..
  have hD' : 2*(k+d)≤d*D := by
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (le_max_right ..)
  let μ := min (a/2) (1/8)
  have hμ : 0<μ := lt_min (by positivity) (by norm_num)
  let A := 2*Real.exp (μ*(R₀:ℝ))+F+exteriorThermalSourcePrefactor+16
  have hA : 0<A := by
    unfold A
    have := exterior_thermal_prefactor_nonneg
    positivity
  let ν := min (θ/2) (d/2)
  have hν : 0<ν := lt_min (by positivity) (by positivity)
  let c := min μ (ν/2)
  have hc : 0<c := lt_min hμ (by positivity)
  let C := (B₀+16*H)*(1+8/ν)^4*Real.exp (ν/2)+A*Real.exp μ/(1-Real.exp (-μ))
  have hDen : 0<1-Real.exp (-μ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,c,D,hC,hc,hD,?_⟩
  intro K g hKg hk L b i X hXH hX hXn ℓ r B Q hQ e hQ' t S P hTilt
  have hSeries := exterior_tfim_common_clock_iterate_bound L b K g i R₀ hR₀ X hXH hX hXn
    (fun j=>F*Real.exp (-a*(r j:ℝ))) (fun _=>by positivity) k hk hTilt
  have hS : ‖S‖≤1 := (exterior_normalized_source_norm hQ X).trans hXn
  have hp (j : ℕ) (a : B j×Fin 3) :
      (exteriorTFIMRegionalProposal L (B j) a).IsHermitian := pauliProposals_isHermitian L _
  have hn (j : ℕ) (a : B j×Fin 3) :
      ‖exteriorTFIMRegionalProposal L (B j) a‖≤1 := norm_pauliProposals_spectral_le ..
  have hP (j : ℕ) : ‖P j‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ _
      (hp j) (hn j)
      _ (Real.exp_pos _).le
  let T := purificationTransportTerm S P
  have hT : ∀j,‖T j‖≤A*Real.exp (-μ*(r j:ℝ)) :=
    exterior_thermal_commutator_term_bound S P hS hP R₀ hR₀ F a hF ha hSeries
  let Z := spinLightConeBall b i ℓ
  let Qc := spinInteriorHamiltonian (bonds L b) Z K g
  let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) Z K g
  let Sc := exteriorApproxGibbsSource Qc X (((gibbsDensity Q hQ).matrix*X).trace.re)
  let Pc (j m : ℕ) := exteriorDoubledHeatEuclidean hQc
    (exteriorTFIMRegionalProposal L (B (min m j))) (t (min m j))
  let U j := purificationTransportTerm Sc (Pc j) j
  let δ := (B₀+16*H)*((ℓ:ℝ)+1)^3*Real.exp (-ν*(ℓ:ℝ))
  have hU (j : ℕ) (hj : D*(1+(r j:ℝ))^4≤(ℓ:ℝ)) :
      exteriorDoubledLocalCLM (Z:Set (Site L)) (U j) ∧ ‖T j-U j‖≤δ := by
    obtain ⟨hjℓ,hjr,hjp⟩ := exterior_quartic_rule_bounds D hD (r j) ℓ hj
    have h := hCut K g hKg k hk₀ L b i R₀ X hX j ℓ hjℓ
    change exteriorDoubledLocalCLM (Z:Set (Site L)) (U j) ∧
      ‖T j-U j‖≤‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖+
        4*‖Sc‖*((j+1:ℕ):ℝ)*(t j*(B j).card*H*Real.exp (-d*((ℓ:ℝ)-(r j:ℝ)-1))) at h
    refine ⟨h.1,h.2.trans ?_⟩
    have hR₀r : (R₀:ℝ)≤(r j:ℝ) := by
      unfold r
      exact_mod_cast exterior_dyadic_radius_base_le R₀ j
    have hR₀ℓ : R₀≤ℓ := by
      exact_mod_cast (show (R₀:ℝ)≤(ℓ:ℝ) by linarith only [hjr,hR₀r,Nat.cast_nonneg (α:=ℝ) R₀])
    have hScreen := exterior_tfim_uniform_screen_cut_error M hM K g hKg L b i R₀ ℓ hR₀ℓ X hX
    have hExp : Real.exp (-θ*((ℓ:ℝ)-1-(R₀:ℝ)))≤Real.exp (-ν*(ℓ:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hθ' : ν≤θ/2 := min_le_left ..
      nlinarith only [mul_nonneg hθ.le (show 0≤(ℓ:ℝ)/2-1-(R₀:ℝ) by linarith only [hjr,hR₀r]),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ) (sub_nonneg.mpr hθ')]
    have hCard₀ : ((spinLightConeBall b i R₀).card:ℝ)≤((2*R₀+1:ℕ):ℝ)^2 := by
      exact_mod_cast card_spinLightConeBall_le_square b i R₀
    have hScut : ‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖≤B₀*Real.exp (-ν*(ℓ:ℝ)) := by
      change ‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖≤
        (2*sechExpMoment (θ*w))^2*((2+10*((spinLightConeBall b i R₀).card:ℝ)*M)*‖X‖*
          Real.exp (-θ*((ℓ:ℝ)-1-(R₀:ℝ)))) at hScreen
      apply hScreen.trans
      unfold B₀
      calc
        _ ≤ (2*sechExpMoment (θ*w))^2*((2+10*((2*R₀+1:ℕ):ℝ)^2*M)*1*Real.exp (-ν*(ℓ:ℝ))) := by
          gcongr
        _ = _ := by simp [mul_assoc]
    have htcut := exterior_heat_clock_cut_scalar k d D hk₀ hd hD hD' (r j) ℓ hj
    have htbound : t j*Real.exp (-d*((ℓ:ℝ)-(r j:ℝ)-1))≤Real.exp (-ν*(ℓ:ℝ)) := by
      apply htcut.trans
      apply Real.exp_le_exp.mpr
      have hν' : ν≤d/2 := min_le_right ..
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ) (sub_nonneg.mpr hν')]
    have hSc : ‖Sc‖≤1 := (exterior_approx_gibbs_source_norm hQc X _).trans
      (by linarith only [exterior_gibbs_test_abs_le_norm hQ X,hXn])
    have hl : (r j:ℝ)≤(ℓ:ℝ) := by linarith only [hjr,Nat.cast_nonneg (α:=ℝ) (r j)]
    have hJ : ((j+1:ℕ):ℝ)≤(ℓ:ℝ)+1 := by
      have h' : (j:ℝ)≤(r j:ℝ) := by unfold r; exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j
      push_cast
      linarith only [h',hl]
    have hCard : ((B j).card:ℝ)≤(2*((ℓ:ℝ)+1))^2 := by
      have h' : ((B j).card:ℝ)≤(2*(r j:ℝ)+1)^2 := by
        exact_mod_cast card_spinLightConeBall_le_square b i (r j)
      exact h'.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hl]) _)
    calc
      _ = ‖gibbsSourceScreen Q X-gibbsSourceScreen Qc X‖+
        (4*‖Sc‖*((j+1:ℕ):ℝ)*((B j).card:ℝ)*H)*(t j*Real.exp (-d*((ℓ:ℝ)-(r j:ℝ)-1))) := by ring
      _ ≤ B₀*Real.exp (-ν*(ℓ:ℝ))+
        (4*1*((ℓ:ℝ)+1)*(2*((ℓ:ℝ)+1))^2*H)*Real.exp (-ν*(ℓ:ℝ)) := by
          gcongr
      _ ≤ δ := by
        unfold δ
        have hℓ' : (1:ℝ)≤((ℓ:ℝ)+1)^3 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) ℓ])
        have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ' hB₀)
          (Real.exp_pos (-ν*(ℓ:ℝ))).le
        nlinarith only [he]
  obtain ⟨hV,hVd⟩ := exterior_canonical_quartic_prefix_bound (Z:Set (Site L)) R₀ hR₀ D
    (by linarith only [hD]) ℓ T U A μ δ hA.le hμ (by unfold δ; positivity) hT hU
  refine ⟨hV,hVd.trans ?_⟩
  let y := Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))
  have hy : 0≤y := Real.sqrt_nonneg _
  have hE : Real.exp (-(ν/2)*y)≤Real.exp (-c*y) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hy (sub_nonneg.mpr (min_le_right μ (ν/2)))])
  have hF' : Real.exp (-μ*y)≤Real.exp (-c*y) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hy (sub_nonneg.mpr (min_le_left μ (ν/2)))])
  have hOpt := exterior_prefix_poly_exp_absorb ν D hν (by linarith only [hD]) ℓ
  change ((ℓ:ℝ)+1)^4*Real.exp (-ν*(ℓ:ℝ))≤
    (1+8/ν)^4*Real.exp (ν/2)*Real.exp (-(ν/2)*y) at hOpt
  calc
    _ = (B₀+16*H)*(((ℓ:ℝ)+1)^4*Real.exp (-ν*(ℓ:ℝ)))+
      (A*Real.exp μ/(1-Real.exp (-μ)))*Real.exp (-μ*y) := by unfold δ; ring
    _ ≤ (B₀+16*H)*((1+8/ν)^4*Real.exp (ν/2)*Real.exp (-c*y))+
      (A*Real.exp μ/(1-Real.exp (-μ)))*Real.exp (-c*y) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hOpt.trans
          (mul_le_mul_of_nonneg_left hE (by positivity))) (by positivity))
          (mul_le_mul_of_nonneg_left hF' (by positivity))
    _ = _ := by unfold C; ring

end TFIMCKG
