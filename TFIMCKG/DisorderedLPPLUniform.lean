module
public import TFIMCKG.DisorderedLPPLLargeRadius
public import TFIMCKG.DisorderedLPPLFiniteCases
/-! Exact original Gibbs marginal in free and periodic squares. The
only equilibrium inputs are the named free-square BG and finite DSS.
Neither perturbation size nor a finite-volume seam threshold enters
the constants. The statement first uses bounded observation budgets. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix Matrix.Norms.L2Operator

def disorderedPhysicalPerturbedGibbs {N : ℕ} (bnd : Boundary) (U : Finset (Site N))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) :
    FaithfulDensityMatrix (SpinConfig (Site N)) :=
  gibbsDensity (hamiltonian N bnd K g+spinEmbedExterior U V)
    ((hamiltonian_isHermitian N bnd K g).add (disorderedSpinEmbedExterior_hermitian U V hV))

theorem disorderedPhysicalLPPL_noExterior {N : ℕ} (U : Finset (Site N)) (P : Finset U)
    (bnd : Boundary) (K g : ℝ) (he : ¬∃ c : Site N,c∉U)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian)
    (B : ℝ) (hB : 0≤B) :
    let ρ₁ := disorderedPhysicalPerturbedGibbs bnd U K g V₁ hv₁
    let ρ₂ := disorderedPhysicalPerturbedGibbs bnd U K g V₂ hv₂
    matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤B := by
  intro ρ₁ ρ₂
  have hFull (c : Site N) : c∈U := by
    by_contra hc
    exact he ⟨c,hc⟩
  let Q := hamiltonian N bnd K g
  have hρ (V : SpinCutMatrix (SpinOutside U)) (hv : V.IsHermitian) :
      (disorderedPhysicalPerturbedGibbs bnd U K g V hv).matrix=
        (gibbsDensity Q (hamiltonian_isHermitian N bnd K g)).matrix := by
    obtain ⟨c,hc⟩ := disorderedExterior_scalar_of_noSites U hFull V hv
    let F (H : SpinCutMatrix (Site N)) := (partitionFunction H)⁻¹ • gibbsWeight H
    change F (Q+spinEmbedExterior U V)=F Q
    rw [hc]
    have hh : (Q+(c:ℂ)•(1:SpinCutMatrix (Site N))).IsHermitian := by
      rw [←hc]
      exact (hamiltonian_isHermitian N bnd K g).add (disorderedSpinEmbedExterior_hermitian U V hv)
    exact disorderedGibbsDensity_scalar Q (hamiltonian_isHermitian N bnd K g) c hh
  change matrixTraceNorm
    (disorderedPhysicalObservationMarginal U P
      ((disorderedPhysicalPerturbedGibbs bnd U K g V₁ hv₁).matrix-
       (disorderedPhysicalPerturbedGibbs bnd U K g V₂ hv₂).matrix))≤_
  rw [hρ V₁ hv₁,hρ V₂ hv₂,sub_self]
  apply disorderedPhysicalObservationMarginal_traceNorm U P 0 B hB
  intro O _
  simpa using hB


def disorderedLPPLFloorProfile {K g C ξ : ℝ} {k₀ : ℕ}
    (D E₀ A₀ : ℕ) (q : DisorderedLPPLParameters K g C ξ k₀) : ℝ :=
  let R := 15+12*(D+1)+3*(q.L+1)
  max (2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ))*q.M) (2*Real.exp (q.α*(R:ℝ)))

theorem disorderedLPPLFloorProfile_nonneg {K g C ξ : ℝ} {k₀ : ℕ}
    (D E₀ A₀ : ℕ) (q : DisorderedLPPLParameters K g C ξ k₀) :
    0≤disorderedLPPLFloorProfile D E₀ A₀ q := by
  unfold disorderedLPPLFloorProfile
  exact (show (0:ℝ)≤2*Real.exp _ by positivity).trans (le_max_right _ _)

set_option maxHeartbeats 1000000 in
theorem disorderedPhysicalLPPL_fixed_parameters {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (D k₀ E₀ A₀ : ℕ) (q : DisorderedLPPLParameters K g C ξ k₀) :
      ∀ (N : ℕ) (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (a₀ : U) (r : ℕ),
        a₀.1∈disorderedObservationSites U P →
        (∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D) →
        (∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance bnd a c) →
        (disorderedObservationTrueCollar bnd U P).card≤k₀ →
        (disorderedTouchedBonds bnd (disorderedObservationSites U P)).card≤E₀ →
        Fintype.card (SpinOutside P)≤A₀ →
        ∀ (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian),
          let ρ₁ := disorderedPhysicalPerturbedGibbs bnd U K g V₁ hv₁
          let ρ₂ := disorderedPhysicalPerturbedGibbs bnd U K g V₂ hv₂
          matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
            disorderedLPPLFloorProfile D E₀ A₀ q*Real.exp (-q.α*(r:ℝ)) := by
  let R := 15+12*(D+1)+3*(q.L+1)
  let M₁ := 2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ))*q.M
  let M₂ := 2*Real.exp (q.α*(R:ℝ))
  let M := disorderedLPPLFloorProfile D E₀ A₀ q
  have hM₁ : 0≤M₁ := by dsimp only [M₁]; exact mul_nonneg (by positivity) q.hM
  have hM : 0≤M := disorderedLPPLFloorProfile_nonneg D E₀ A₀ q
  intro N bnd U P a₀ r hAnchor hDiam hFar hk hE hA V₁ V₂ hv₁ hv₂ ρ₁ ρ₂
  by_cases he : ∃ c : Site N,c∉U
  · by_cases hr : R≤r
    · have hLarge : 15≤r := by dsimp only [R] at hr; omega
      have hScale : q.L+1≤r/3+1 := by dsimp only [R] at hr; omega
      have hRad : 12*(D+1)≤r := by dsimp only [R] at hr; omega
      have h₁ := (hamiltonian_isHermitian N bnd K g).add
        (disorderedSpinEmbedExterior_hermitian U V₁ hv₁)
      have h₂ := (hamiltonian_isHermitian N bnd K g).add
        (disorderedSpinEmbedExterior_hermitian U V₂ hv₂)
      exact (disorderedPhysicalLPPL_largeRadius bnd U P a₀ D k₀ E₀ A₀ r hLarge hRad hAnchor
        hDiam hFar he hk hE hA K g C ξ hK hg hC hξ hBG hDSS q hScale
        V₁ V₂ hv₁ hv₂ h₁ h₂).trans
          (mul_le_mul_of_nonneg_right (show M₁ ≤ M from le_max_left _ _) (by positivity))
    · have hR : (r:ℝ)≤(R:ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hr).le
      have h : 2≤M₂*Real.exp (-q.α*(r:ℝ)) := by
        dsimp only [M₂]
        rw [mul_assoc,←Real.exp_add]
        have hh : 0≤q.α*(R:ℝ)+ -q.α*(r:ℝ) := by
          have hq := mul_le_mul_of_nonneg_left hR q.hα.le
          linarith
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp hh) (by norm_num : (0:ℝ)≤2)
      exact (disorderedPhysicalObservationMarginal_two U P ρ₁ ρ₂).trans (h.trans
        (mul_le_mul_of_nonneg_right (show M₂ ≤ M from le_max_right _ _) (by positivity)))
  · exact disorderedPhysicalLPPL_noExterior U P bnd K g he V₁ V₂ hv₁ hv₂ _ (by positivity)

set_option maxHeartbeats 1000000 in
theorem disorderedPhysicalLPPL_uniform_floor {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (D k₀ E₀ A₀ : ℕ) :
    ∃ α M : ℝ,0<α ∧ 0≤M ∧
      ∀ (N : ℕ) (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (a₀ : U) (r : ℕ),
        a₀.1∈disorderedObservationSites U P →
        (∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D) →
        (∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance bnd a c) →
        (disorderedObservationTrueCollar bnd U P).card≤k₀ →
        (disorderedTouchedBonds bnd (disorderedObservationSites U P)).card≤E₀ →
        Fintype.card (SpinOutside P)≤A₀ →
        ∀ (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian),
          let ρ₁ := disorderedPhysicalPerturbedGibbs bnd U K g V₁ hv₁
          let ρ₂ := disorderedPhysicalPerturbedGibbs bnd U K g V₂ hv₂
          matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
            M*Real.exp (-α*(r:ℝ)) := by
  obtain ⟨q⟩ := disorderedLPPLParameters_exists K g C ξ hξ k₀
  exact ⟨q.α,disorderedLPPLFloorProfile D E₀ A₀ q,q.hα,disorderedLPPLFloorProfile_nonneg D E₀ A₀ q,
    disorderedPhysicalLPPL_fixed_parameters hK hg hC hξ hBG hDSS D k₀ E₀ A₀ q⟩

end TFIMCKG
