module
public import TFIMCKG.EntropyFlowUniformDressedH
public import TFIMCKG.EntropyFlowUniformModularTransfer
public import TFIMCKG.RegionalEntropyDerivativeBound
public import TFIMCKG.DisorderedManuscriptFlow

/-! The complete H side of the §7.5 estimate on the actual cubic path.
Compact-box constants precede the endpoint couplings, position, lattice,
source count, Kraus rank, filter time and expansion scale. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators

theorem entropyFlow_regionalH_uniform_envelope (M A : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ θ C D : ℝ,0<θ ∧ 0≤C ∧ 0≤D ∧
    ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r₀ j s : ℕ),
    regionalClockRadius θ A (regionalExpansionScale r₀ j)≤s → ∀ u : ℝ,
    regionalEntropyHSBound b x K g p false (regionalEntropyScaleH b K g A r₀ j x)
      ((1+|u|)^p * (C*((1+4*((s:ℝ)+1))^(p+6)+D))) u := by
  obtain ⟨θ,D,hθ,hD,hH⟩ := entropyFlow_uniform_regional_H_moment M hM (p+6)
  obtain ⟨C,hC,hF⟩ := entropyFlow_uniform_modular_HS_moment.{0} M hM p
  refine ⟨θ,C,D,hθ,hC,hD,?_⟩
  intro K g hKg L b x r₀ j s hs u
  let r := regionalExpansionScale r₀ j
  let B := spinLightConeBall b x r
  let t := Real.exp (A*(1+(r:ℝ))^4)
  let H := regionalEntropyScaleH b K g A r₀ j x
  have ht : 0≤t := (Real.exp_pos _).le
  obtain ⟨hr,_,hj⟩ := regionalClockRadius_controls θ A hθ r
  have hB : B⊆spinLightConeBall b x s := by
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b x y s).mpr
      (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le (hr.trans hs))
  have hClock : t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) := by
    apply (hj L b x).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hθ.le
  have hMoment := hH K g hKg L b x B s hB t ht hClock
  have hHerm (a : regionalPairIndex L) : partnerSignedAdjoint false (H a) := by
    unfold H regionalEntropyScaleH tfimRegionalH
    exact (entropyHermitianKrausList_isHermitian _ _ a).eq
  have h := hF K g hKg L b x false H _ hHerm hMoment u
  have hReorder : (1+|u|)^p * (C*((1+4*((s:ℝ)+1))^(p+6)+D)) =
      C*(1+|u|)^p*((1+4*((s:ℝ)+1))^(p+6)+D) := by ring
  rw [hReorder]
  exact h

/-- One H envelope works for the entire original cubic path, for every
endpoint in the prescribed compact coupling box. Any C-side clock larger
than the indicated H clock can be used unchanged in the two-sided budget. -/
theorem entropyFlow_cubic_path_H_uniform_envelope (M A : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ θ C D : ℝ,0<θ ∧ 0≤C ∧ 0≤D ∧
    ∀(K g : ℝ),0≤K → 0≤g → max K g≤M → ∀ τ∈Icc (0:ℝ) 1,
    ∀(L : ℕ) (b : Boundary) (x : Site L) (r₀ j s : ℕ),
    regionalClockRadius θ A (regionalExpansionScale r₀ j)≤s → ∀u : ℝ,
    let K' := disorderedManuscriptK K τ
    let g' := disorderedManuscriptG g τ
    regionalEntropyHSBound b x K' g' p false (regionalEntropyScaleH b K' g' A r₀ j x)
      ((1+|u|)^p * (C*((1+4*((s:ℝ)+1))^(p+6)+D))) u := by
  obtain ⟨θ,C,D,hθ,hC,hD,h⟩ := entropyFlow_regionalH_uniform_envelope M A hM p
  refine ⟨θ,C,D,hθ,hC,hD,?_⟩
  intro K g hK hg hKg τ hτ L b x r₀ j s hs u K' g'
  exact h K' g' ((disorderedManuscript_parametersBound K g hK hg τ hτ).trans hKg)
    L b x r₀ j s hs u

end TFIMCKG
