module
public import TFIMCKG.EntropyFlowUniformPairEnvelopes

/-! Exactly the named §7.5 H/C inputs for arbitrary actual normalized
source labels along the cubic path. No entropy or C–D–L estimates are
assumed or used. The separate physical relaxation and absorption remain. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem entropyFlow_cubic_path_uniform_pair_envelopes (B₀ clock b₀ D E Q : ℝ)
    (hB₀ : 0≤B₀) (hb : 0<b₀) (hD : 0≤D) (hE : 0≤E) (hQ : 0≤Q)
    (r₀ : ℕ) (hr : 2≤r₀) :
    ∃ Z₁ Z₂ : ℕ→ℝ, (∀j,0≤Z₁ j) ∧ (∀j,0≤Z₂ j) ∧ Summable (fun j=>Z₁ j*Z₂ j) ∧
    ∀ (K g : ℝ),0≤K → 0≤g → max K g≤B₀ → ∀τ∈Icc (0:ℝ) 1,
    let K' := disorderedManuscriptK K τ
    let g' := disorderedManuscriptG g τ
    ∀ (L : ℕ) (b : Boundary) (x : Site L) (o : SpinCutMatrix (Site L)),
    o.IsHermitian → ‖o‖≤Q → o∈spinCutAlgebra (spinLightConeBall b x r₀ : Set _) →
    let Φ j := (regionalResidualChannel b K' g' clock x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let R := regionalExpansionScale r₀
    (∀j,‖Φ j o‖≤D*Real.exp (-b₀*(R j:ℝ))) →
    (∀j k,k<j → ∀Y,‖Φ j (Φ k Y)-Φ j Y‖≤(E*Real.exp (-b₀*(R j:ℝ)))*‖Y‖) →
    ∀ j u v,
    regionalEntropyHSBound b x K' g' 4 false (regionalEntropyScaleH b K' g' clock r₀ j x)
        ((1+|u|)^4*Z₁ j) u ∧
      regionalEntropyHSBound b x K' g' 4 true (regionalEntropyScaleC b K' g' clock r₀ j (fun _=>o) x)
        ((1+|v|)^4*Z₂ j) v := by
  obtain ⟨θ,η,a,U,V,hθ,hη,ha,hU,hV,hScales⟩ :=
    entropyFlow_uniform_actual_entropy_pair_scales B₀ clock b₀ D E Q hB₀ hb hD hE hQ 4
  let s := regionalCombinedCore θ η clock r₀
  let Z₁ (j : ℕ) := U*(1+(s j:ℝ))^10
  let Z₂ (j : ℕ) := V*(1+(s j:ℝ))^12*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ))
  obtain ⟨hSum,h⟩ := hScales r₀ hr
  refine ⟨Z₁,Z₂,?_,?_,hSum,?_⟩
  · intro j
    unfold Z₁
    positivity
  · intro j
    unfold Z₂
    positivity
  intro K g hK hg hKg τ hτ K' g' L b x o ho hon hol Φ R hm hAbs j u v
  exact h K' g' ((disorderedManuscript_parametersBound K g hK hg τ hτ).trans hKg)
    L b x o ho hon hol hm hAbs j u v

end TFIMCKG
