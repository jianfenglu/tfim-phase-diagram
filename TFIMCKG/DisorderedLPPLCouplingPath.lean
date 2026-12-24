module
public import TFIMCKG.DisorderedLPPLDiameter
public import TFIMCKG.DisorderedLPPLRectangle
/-! Uniform LPPL on the full fixed-positive-field interaction segment,
not a pointwise invocation of the positive-rate theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000 in
theorem disorderedPhysicalLPPL_coupling_interval {K g C ξ : ℝ}
    (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) (D : ℕ) :
    ∃ α M : ℝ,0<α ∧ 0≤M ∧
      ∀ (J : ℝ),0≤J → J≤K → ∀ (N : ℕ) (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (a₀ : U) (r : ℕ),
        a₀.1∈disorderedObservationSites U P →
        (∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D) →
        (∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance bnd a c) →
        ∀ (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian),
          let ρ₁ := disorderedPhysicalPerturbedGibbs bnd U J g V₁ hv₁
          let ρ₂ := disorderedPhysicalPerturbedGibbs bnd U J g V₂ hv₂
          matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))
            ≤ M*Real.exp (-α*(r:ℝ)) := by
  let R := 2*(D+1)+3
  let m := (2*(D+1)+1)^2
  obtain ⟨q⟩ := disorderedLPPLParameters_exists K g C ξ hξ m
  let α := q.α
  let M := disorderedLPPLFloorProfile D (2^m) m q
  have hα := q.hα
  have hM : 0≤M := disorderedLPPLFloorProfile_nonneg D (2^m) m q
  let M' := max M (2*Real.exp (α*(R:ℝ)))
  have hM' : 0≤M' := hM.trans (le_max_left _ _)
  refine ⟨α,M',hα,hM',?_⟩
  intro J hJ hJK N bnd U P a₀ r hAnchor hDiam hFar V₁ V₂ hv₁ hv₂ ρ₁ ρ₂
  let qJ := disorderedLPPLParameters_restrict_coupling q hJ hJK hg.le hC.le hξ.le
  have hBGJ : DisorderedFreeSquareBG J g C ξ :=
    disorderedFreeSquareBG_rectangle hJ hJK hg.le le_rfl hBG
  have hPrice : disorderedLPPLFloorProfile D (2^m) m qJ≤M := by
    unfold disorderedLPPLFloorProfile M
    change max
      (2*Real.exp (2*(J*((2^m:ℕ):ℝ))+g*(m:ℝ))*q.M)
      (2*Real.exp (q.α*((15+12*(D+1)+3*(q.L+1):ℕ):ℝ)))≤_
    have hJ' : 2*(J*((2^m:ℕ):ℝ))+g*(m:ℝ)≤2*(K*((2^m:ℕ):ℝ))+g*(m:ℝ) := by
      gcongr
    exact max_le_max (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJ') (by norm_num)) q.hM) le_rfl
  have small (hr : r≤R) :
      matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
        M'*Real.exp (-α*(r:ℝ)) := by
    have hR : (r:ℝ)≤(R:ℝ) := by exact_mod_cast hr
    have h := mul_le_mul_of_nonneg_left hR hα.le
    have ht : 1≤Real.exp (α*(R:ℝ)+ -α*(r:ℝ)) := Real.one_le_exp (by linarith)
    calc
      _ ≤ 2 := disorderedPhysicalObservationMarginal_two U P ρ₁ ρ₂
      _ ≤ (2*Real.exp (α*(R:ℝ)))*Real.exp (-α*(r:ℝ)) := by
        rw [mul_assoc,←Real.exp_add]
        exact (mul_one 2).symm.trans_le (mul_le_mul_of_nonneg_left ht (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have generic (c : DisorderedOpenBallChart bnd a₀.1 (D+1)) :
      matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
        M'*Real.exp (-α*(r:ℝ)) := by
    obtain ⟨hk,hE,hA⟩ := disorderedObservationCaps_of_chart bnd U P a₀ D hDiam c
    have hU := disorderedPhysicalLPPL_fixed_parameters hJ hg hC hξ hBGJ hDSS
      D m (2^m) m qJ N bnd U P a₀ r hAnchor hDiam hFar hk hE hA V₁ V₂ hv₁ hv₂
    exact hU.trans
      (mul_le_mul_of_nonneg_right (hPrice.trans (le_max_left _ _)) (by positivity))
  cases bnd
  · exact generic (disorderedOpenFreeChart a₀.1 (D+1))
  · by_cases hN : R≤N
    · let : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a₀.1.1.isLt)⟩
      exact generic (disorderedOpenPeriodicChart a₀.1 (D+1) hN)
    · by_cases he : ∃ c : Site N,c∉U
      · obtain ⟨c,hc⟩ := he
        have h := (hFar a₀.1 hAnchor c hc).trans (disorderedPeriodicDistance_le_side _ _)
        exact small (h.trans (Nat.lt_of_not_ge hN).le)
      · -- The no-exterior case is identically zero for every separation,
        -- even on a small torus whose periodic chart does not unwrap.
        exact disorderedPhysicalLPPL_noExterior U P .periodic J g he V₁ V₂ hv₁ hv₂ _ (by positivity)

end TFIMCKG
