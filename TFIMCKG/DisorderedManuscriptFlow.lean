module
public import TFIMCKG.DisorderedManuscriptSources
public import TFIMCKG.DisorderedManuscriptThermalClock
/-! Actual two-way Gibbs-vector flow along the manuscript path.
This corollary is the fast-side flow input, not itself MLSI. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

theorem disorderedManuscript_parametersBound (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    max |disorderedManuscriptK K s| |disorderedManuscriptG g s|≤max K g := by
  have hu := disorderedCubicPositive_range (2*s-1) (by linarith [hs.2])
  have hv := disorderedCubicPositive_range (1-2*s) (by linarith [hs.1])
  have h₁ : 0≤1-disorderedCubicPositive (1-2*s) := sub_nonneg.mpr hv.2
  have h₂ : 1-disorderedCubicPositive (1-2*s)≤1 := sub_le_self _ hv.1
  unfold disorderedManuscriptK disorderedManuscriptG
  rw [abs_of_nonneg (mul_nonneg hK hu.1),abs_of_nonneg (mul_nonneg hg h₁)]
  exact max_le_max (mul_le_of_le_one_right hK hu.2) (mul_le_of_le_one_right hg h₂)

set_option maxHeartbeats 1400000 in
theorem disorderedManuscript_twoWayFlow {K g C ξ : ℝ} (hK : 0≤K) (hg : 0<g)
    (hC : 0<C) (hξ : 0<ξ) (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (k : ℝ) (hk : 0≤k)
    (hHeat : ∀s∈Icc (0:ℝ) 1,
      exteriorThermalHeatRate (disorderedManuscriptK K s) (disorderedManuscriptG g s)≤k) :
    ∃ C₀ α : ℝ,0≤C₀ ∧ 0<α ∧ ∀ (N : ℕ) (b : Boundary),
      let Q s := hamiltonian N b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let hQ s := hamiltonian_isHermitian N b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (Q s) (hQ s))
      ∃ U : ℝ→ExteriorLROp (Site N), U 0=1 ∧
        (∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s) ∧
        exteriorLRBothOrientations N b U C₀ α := by
  obtain ⟨m,hm,hmK,hmg⟩ := disorderedManuscriptSource_copy_choice K g
  have hR₀ : 0<(2:ℕ) := by decide
  obtain ⟨F,a,hF,ha,hLPPL⟩ := disorderedManuscriptPathLPPL hK hg hC hξ hBG hDSS 2 hR₀
  obtain ⟨C₀,α,hC₀,hα,hFlow⟩ := exterior_tfim_gibbs_flow_locality
    (5*m) 2 hR₀ (max K g) k F a (hK.trans (le_max_left _ _)) hk hF ha
  refine ⟨C₀,α,hC₀,hα,?_⟩
  intro N b Q hQ Ω
  let ι := DisorderedManuscriptSourceLabel N b m
  let i (j : ι) := disorderedManuscriptSourceAnchor m j
  let X (j : ι) := disorderedManuscriptSource K g m j
  have hcK : ContinuousOn (disorderedManuscriptK K) (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptK_deriv K s).continuousAt.continuousWithinAt
  have hcG : ContinuousOn (disorderedManuscriptG g) (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptG_deriv g s).continuousAt.continuousWithinAt
  have hSup : ∀j s, s∈Icc (0:ℝ) 1 →
      X j s∈spinCutAlgebra (spinLightConeBall b (i j) 2:Set (Site N)) :=
    fun j s _=>disorderedManuscriptSource_support K g m j s
  have hNorm : ∀j s, s∈Icc (0:ℝ) 1→‖X j s‖≤1 :=
    disorderedManuscriptSource_norm K g hK hg.le m hm hmK hmg
  have hL := hLPPL N b i X hSup hNorm
  obtain ⟨U,hU,hUnit,hLoc⟩ := hFlow N b (disorderedManuscriptK K) (disorderedManuscriptG g) i X
    (disorderedManuscriptSource_siteCount (b:=b) m) hcK hcG
    (fun j=>(disorderedManuscriptSource_continuous K g m j).continuousOn)
    (fun j s _=>disorderedManuscriptSource_hermitian K g m j s) hSup hNorm
    (disorderedManuscript_parametersBound K g hK hg.le) hHeat
    (fun s _=>disorderedManuscriptSource_derivative K g m hm s) hL
  exact ⟨U,hU,fun s hs=>(hUnit s hs).2,hLoc⟩

theorem disorderedManuscript_twoWayFlow_of_BG_DSS {K g C ξ : ℝ} (hK : 0≤K) (hg : 0<g)
    (hC : 0<C) (hξ : 0<ξ) (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
:
    ∃ C₀ α : ℝ,0≤C₀ ∧ 0<α ∧ ∀ (N : ℕ) (b : Boundary),
      let Q s := hamiltonian N b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let hQ s := hamiltonian_isHermitian N b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (Q s) (hQ s))
      ∃ U : ℝ→ExteriorLROp (Site N), U 0=1 ∧
        (∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s) ∧
        exteriorLRBothOrientations N b U C₀ α := by
  obtain ⟨k,hk,hHeat⟩ := disorderedManuscript_heatCeiling K g
  exact disorderedManuscript_twoWayFlow hK hg hC hξ hBG hDSS k hk hHeat

end TFIMCKG
