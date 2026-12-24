module
public import TFIMCKG.ExteriorTiltedPhysicalLowClock
public import TFIMCKG.ExteriorTiltedClockUniformTail
public import TFIMCKG.ExteriorTiltedPhysicalSlabSupport
public import TFIMCKG.ExteriorTiltedSourceCollar

/-! Physical end-to-end low/high estimate (6.6), with the only scalar
low-commutator budget written explicitly. The two cuts use one single
arbitrary-tilted Hamiltonian and its own fixed Gibbs vector. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

private theorem exterior_tilt_far_coeff_nonneg (K g d e : ℝ) (hd : 0≤d) (he : 0≤e) :
    0≤exteriorTiltFarFixedClockCoefficient K g d e := by
  unfold exteriorTiltFarFixedClockCoefficient exteriorFarGaussianClock
    exteriorFarFrequencyMoment sechExpMoment
  have h₀ := exterior_far_gaussian_zeroth_nonneg
  have h₁ (a : ℝ) := exterior_far_gaussian_growth_nonneg a
  have h₂ : 0≤∫ z : ℝ,gaussianWeight z*exteriorFarFrequencyEnvelope z^2 :=
    integral_nonneg (fun z=>mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _))
  have h₃ : 0≤∫ v : ℝ,gaussianParentTimeWeight v :=
    integral_nonneg (fun _=>(gaussianParentTimeWeight_pos _).le)
  have h₄ (a : ℝ) : 0≤∫ v : ℝ,gaussianParentTimeWeight v*Real.exp (a*|v|) :=
    integral_nonneg (fun v=>mul_nonneg (gaussianParentTimeWeight_pos v).le (Real.exp_pos _).le)
  apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₀) h₂)
  exact add_nonneg (mul_nonneg (mul_nonneg h₀ (by linarith)) h₃)
    (mul_nonneg (mul_nonneg (h₁ _) (by linarith)) (h₄ _))

set_option maxHeartbeats 2200000 in
/-- Literal slot in Lemma 6.4 where the scalar clock is paid. The candidate
cut is not substituted for either of the two physical heat semigroups. -/
theorem exterior_tilted_actual_606 (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧
      ∀ (L : ℕ) (b : Boundary) (K g : ℝ),max |K| |g|≤M →
      ∀ (i x : Site L) (r R R₀ ℓ : ℕ),r≤R → 0<R₀ →
        R+ℓ≤(tfimCutGraph L b).dist i x →
      ∀ (k D : ℝ),0≤k → exteriorThermalHeatRate K g≤k → 2≤D → 2*(k+c)≤c*D →
      ∀ (O O₀ : SpinCutMatrix (Site L×Bool)) (hO : O.IsHermitian) (d : ℝ), ‖O-O₀‖≤d →
      O₀∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b i r):Set (Site L×Bool)) →
      ∀ (F₀ X : SpinCutMatrix (Site L)) (hF₀ : F₀.IsHermitian), X.IsHermitian →
      F₀∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ) →
      F₀∈spinCutAlgebra ((spinLightConeBall b x ℓ:Set (Site L))ᶜ) →
      X∈spinCutAlgebra (spinLightConeBall b x R₀:Set (Site L)) → ‖X‖≤1 →
      ∀ (F a : ℝ),0≤F → 0<a →
      let rj := exteriorDyadicRadius R₀
      let B j := spinLightConeBall b x (rj j)
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let hQ₀ := hQ.add hF₀
      let e j := exteriorRegisterReindex (spinRegisterSplit (B j))
      (∀ j, exteriorTiltTestEnvelope ((e j) Q) (physicalEmbedding_hermitian (e j).toStarAlgHom hQ)
        ((e j) X) (F*Real.exp (-a*(rj j:ℝ)))) →
      let S := exteriorNormalizedGibbsSource hQ X
      let S₀ := exteriorNormalizedGibbsSource hQ₀ X
      let t j := Real.exp (k*(1+(rj j:ℝ))^4)
      let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
      let T := ∑'j,purificationTransportTerm S P j
      let A := exteriorLRPairedMap (Site L) O
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (Q+F₀) hQ₀)
      let a₀ := min a (1/4:ℝ)/2
      let C₀ := Real.exp (a₀*(R₀:ℝ))+F/2+exteriorThermalSourcePrefactor/2+8
      let Pfs := C₀/(1-Real.exp (-a₀))
      let Tail := (C₀*Real.exp a₀/(1-Real.exp (-a₀)))*
        Real.exp (-a₀*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))
      let e₀ := (2+10*((spinLightConeBall b i r).card:ℝ)*max |K| |g|)*‖O₀‖*
        Real.exp (-(exteriorFarVelocityFraction K g)*((R-1-r:ℕ):ℝ))
      let Δheat := (C*(1+2/(c/4)+2/(c/4)^2))*Real.exp (-(c/4)*(ℓ:ℝ))
      ∀ (δ f : ℝ),0≤δ → 0≤f →
      (Real.exp (k*(ℓ:ℝ)/D)*(3*((ℓ:ℝ)+1)^2)*
          exteriorTiltFarFixedClockCoefficient K g d e₀≤δ) →
      ‖S₀-S‖≤f →
      ‖(S₀-T) (A Ω)‖≤(f+2*Δheat*Pfs+2*Tail)*‖A Ω‖+2*δ*Pfs := by
  obtain ⟨C,c,hC,hc,hLowMismatch⟩ := exterior_tilted_low_clock_mismatch M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro L b K g hKg i x r R R₀ ℓ hr hR₀ hFar k D hk hkTherm hD hBudget
    O O₀ hO d hd hOC F₀ X hF₀ hXH hFC hFX hX hXn F a hF ha rj B Q hQ hQ₀ e hLPPL
    S S₀ t P T A Ω a₀ C₀ Pfs Tail e₀ Δheat δ f hδ hf hδB hSource
  have hIt := exterior_tilted_actual_iterate_exp_envelope L b K g x R₀ hR₀
    X hXH hX hXn F a k hF ha hkTherm hLPPL
  obtain ⟨ha₀,hC₀,hIt⟩ := hIt
  let u j := C₀*Real.exp (-a₀*(rj j:ℝ))
  obtain ⟨N,hpre,huS,hPfs,hTail⟩ :=
    exterior_tilted_iterate_prefix_tail_budgets R₀ hR₀ C₀ a₀ D hC₀ ha₀ (by linarith) ℓ
  have hΔ : 0≤Δheat := by unfold Δheat; positivity
  have hFarClock (j : ℕ) (hj : j<N) :
      ‖exteriorTiltCLMComm
        (exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B j)) (t j)) A‖≤δ := by
    have hClo := hpre j hj
    have hRad := (exterior_quartic_rule_bounds D hD (rj j) ℓ hClo).2.1
    have hrj : rj j≤ℓ := by exact_mod_cast (show (rj j:ℝ)≤(ℓ:ℝ) by linarith)
    have hdis := exterior_tilt_far_source_clock_disjoint (b:=b) i x R (rj j)
      ((Nat.add_le_add_left hrj R).trans hFar)
    have h := exterior_tilted_low_clock_far b K g i x r R (rj j) hr O O₀ hO F₀ hF₀
      d (t j) hd (Real.exp_pos _).le hOC hFC hdis
    apply h.trans
    apply le_trans _ hδB
    have htj : t j≤Real.exp (k*(ℓ:ℝ)/D) := by
      unfold t
      apply Real.exp_le_exp.mpr
      have hD₀ : 0<D := by linarith
      have h := (le_div_iff₀ hD₀).mpr (by simpa only [mul_comm] using hClo)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h hk
    have hcard : ((B j).card:ℝ)≤((ℓ:ℝ)+1)^2 := by
      have hC : ((B j).card:ℝ)≤(2*(rj j:ℝ)+1)^2 := by
        exact_mod_cast card_spinLightConeBall_le_square b x (rj j)
      exact hC.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hRad]) 2)
    have hed : 0≤e₀ := by unfold e₀; positivity
    have hdd : 0≤d := (norm_nonneg _).trans hd
    exact mul_le_mul_of_nonneg_right (mul_le_mul htj
      (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity) (Real.exp_pos _).le)
      (exterior_tilt_far_coeff_nonneg K g d e₀ hdd hed)
  have hMismatch (j : ℕ) (hj : j<N) :
      ‖exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B j)) (t j)-
        P j‖≤Δheat :=
    hLowMismatch K g hKg L b x (rj j) ℓ k D hk hD hBudget (hpre j hj) F₀ hF₀ hFX
  have h := exterior_tilted_606_residue hQ hQ₀ X B t (fun _=>(Real.exp_pos _).le)
    A N Δheat δ f hΔ hδ hf u (fun _=>by unfold u; positivity) huS
      hIt hMismatch hFarClock hSource
  apply h.trans
  have hh₁ := mul_le_mul_of_nonneg_left hPfs (show 0≤2*Δheat by positivity)
  have hh₂ := mul_le_mul_of_nonneg_left hTail (show (0:ℝ)≤2 by norm_num)
  have hh₃ := mul_le_mul_of_nonneg_left hPfs (show 0≤2*δ by positivity)
  apply add_le_add _ hh₃
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact add_le_add (add_le_add le_rfl hh₁) hh₂

end TFIMCKG
