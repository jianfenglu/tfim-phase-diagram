module
public import TFIMCKG.ExteriorTiltedPhysical606
public import TFIMCKG.ExteriorTiltedPhysical607

/-! The near-source part of (6.5), with the literal tilted Gibbs vector.
No central commutator is taken at all: exact tilted stationarity supplies
D=1, and the actual transported excitation is applied only at the end. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

set_option maxHeartbeats 1500000 in
theorem exterior_tilted_near_physical_clock (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧
      ∀ (L : ℕ) (b : Boundary) (K g : ℝ),max |K| |g|≤M →
      ∀ (x : Site L) (R₀ ℓ : ℕ),0<R₀ →
      ∀ (k D : ℝ),0≤k → exteriorThermalHeatRate K g≤k → 2≤D → 2*(k+c)≤c*D →
      ∀ (F₀ X : SpinCutMatrix (Site L)) (hF₀ : F₀.IsHermitian), X.IsHermitian →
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
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (Q+F₀) hQ₀)
      let a₀ := min a (1/4:ℝ)/2
      let C₀ := Real.exp (a₀*(R₀:ℝ))+F/2+exteriorThermalSourcePrefactor/2+8
      let Pfs := C₀/(1-Real.exp (-a₀))
      let Tail := (C₀*Real.exp a₀/(1-Real.exp (-a₀)))*
        Real.exp (-a₀*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))
      let Δheat := (C*(1+2/(c/4)+2/(c/4)^2))*Real.exp (-(c/4)*(ℓ:ℝ))
      ∀ (A : ExteriorLROp (Site L)),‖A‖≤1 →
      ∀ f : ℝ,0≤f → ‖S₀-S‖≤f →
        ‖A ((S₀-T) Ω)‖≤f+2*Δheat*Pfs+2*Tail := by
  obtain ⟨C,c,hC,hc,hLowMismatch⟩ := exterior_tilted_low_clock_mismatch M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro L b K g hKg x R₀ ℓ hR₀ k D hk hkTherm hD hBudget
    F₀ X hF₀ hXH hFX hX hXn F a hF ha rj B Q hQ hQ₀ e hLPPL
    S S₀ t P T Ω a₀ C₀ Pfs Tail Δheat A hA f hf hSource
  obtain ⟨ha₀,hC₀,hIt⟩ := exterior_tilted_actual_iterate_exp_envelope L b K g x R₀ hR₀
    X hXH hX hXn F a k hF ha hkTherm hLPPL
  let u j := C₀*Real.exp (-a₀*(rj j:ℝ))
  obtain ⟨N,hpre,huS,hPfs,hTail⟩ :=
    exterior_tilted_iterate_prefix_tail_budgets R₀ hR₀ C₀ a₀ D hC₀ ha₀ (by linarith) ℓ
  have hΔ : 0≤Δheat := by unfold Δheat; positivity
  have hMismatch (j : ℕ) (hj : j<N) :
      ‖exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B j)) (t j)-
        P j‖≤Δheat :=
    hLowMismatch K g hKg L b x (rj j) ℓ k D hk hD hBudget (hpre j hj) F₀ hF₀ hFX
  have h := exterior_tilted_606_near_residue hQ hQ₀ X B t (fun _=>(Real.exp_pos _).le)
    N Δheat f hΔ hf u (fun _=>by unfold u; positivity) huS hIt hMismatch hSource
  have hΩ : ‖Ω‖=1 := exterior_tilt_gibbs_vector_norm_one _ _
  change ‖(S₀-T) Ω‖ ≤ (f+2*Δheat*(∑ j∈Finset.range N,u j)+2*(∑'j,u (j+N)))*‖Ω‖ at h
  rw [hΩ,mul_one] at h
  have hA' : ‖A ((S₀-T) Ω)‖≤‖(S₀-T) Ω‖ :=
    (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  exact (hA'.trans h).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPfs (by positivity)))
    (mul_le_mul_of_nonneg_left hTail (by positivity)))

end TFIMCKG
