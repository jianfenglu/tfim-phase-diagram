module
public import TFIMCKG.ExteriorRegionalManuscriptVSuppliers
public import TFIMCKG.EntropyFlowActualUniformLocality
public import TFIMCKG.EntropyFlowCubicPairEnvelopes

/-! The common strict-disordered entropy input. A single choice of copied
source family, regional radius and clock supplies the actual V flow, its
two-way locality, the exact operator-series convergence and both H/C
envelopes. Constants precede volume and all path times. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 950000 in
theorem exterior_regional_manuscript_entropy_inputs {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ m r₀ : ℕ,0<m ∧ 4≤r₀ ∧ ∃ A U : ℝ,0≤A ∧ 0≤U ∧
    ∃ Z₁ Z₂ : ℕ→ℝ,(∀j,0≤Z₁ j) ∧ (∀j,0≤Z₂ j) ∧ Summable (fun j=>Z₁ j*Z₂ j) ∧
    ∀ (L : ℕ) (b : Boundary),
      let Kp := disorderedManuscriptK K
      let gp := disorderedManuscriptG g
      let i := disorderedManuscriptSourceAnchor (N:=L) (b:=b) m
      let X := disorderedManuscriptSource (N:=L) (b:=b) K g m
      let q s := hamiltonian_isHermitian L b (Kp s) (gp s)
      let o x s := entropyFlowCenter (q s) (X x s)
      let T s := entropyFlowTFIMExactGenerator L b (Kp s) (gp s) A i r₀ (fun x=>X x s)
      let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b (Kp s) (gp s)) (q s))
      (∀s∈Icc (0:ℝ) 1,∀x,Summable (fun j=>entropyFlowTFIMResidualOperator L b
        (Kp s) (gp s) A (i x) r₀ j (o x s))) ∧
      (∀s∈Icc (0:ℝ) 1,∀ j x u v,
        regionalEntropyHSBound b (i x) (Kp s) (gp s) 4 false
          (regionalEntropyScaleH b (Kp s) (gp s) A r₀ j (i x)) ((1+|u|)^4*Z₁ j) u ∧
        regionalEntropyHSBound b (i x) (Kp s) (gp s) 4 true
          (regionalEntropyScaleC b (Kp s) (gp s) A r₀ j (fun _=>o x s) (i x)) ((1+|v|)^4*Z₂ j) v) ∧
      ∃ V : ℝ→EntropyFlowSpinOp L,V 0=1 ∧
        (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt V (T s*V s) (Icc 0 1) s ∧
          star (V s)*V s=1 ∧ V s*star (V s)=1 ∧ V s (Ω 0)=Ω s) ∧
        entropyFlowLRBothPolynomial L b V U := by
  obtain ⟨m,r₀,hm,hr₄,A,c,D,E,hA,hc,hD,hE,hsuppliers⟩ :=
    exterior_regional_manuscript_actual_V_suppliers hK hg hC hξ hBG hDSS
  have hr₂ : 2≤r₀ := (by decide : 2≤4).trans hr₄
  let B := max K g
  have hB : 0≤B := hK.trans (le_max_left ..)
  let P := 3*B
  have hP : 0≤P := mul_nonneg (by norm_num) hB
  obtain ⟨U,hU,hV⟩ := entropyFlowTFIM_actual_trajectory_with_locality B A c D E P
    hB hc hD hE hP (5*m) r₀ hr₂
  obtain ⟨Z₁,Z₂,hZ₁,hZ₂,hZ,hPairs⟩ := entropyFlow_cubic_path_uniform_pair_envelopes
    B A c D E (2*P) hB hc hD hE (by positivity) r₀ hr₂
  refine ⟨m,r₀,hm,hr₄,A,U,hA,hU,Z₁,Z₂,hZ₁,hZ₂,hZ,?_⟩
  intro L b Kp gp i X q o T Ω
  obtain ⟨hMix,hAbs⟩ := hsuppliers L b
  have hBound (x : DisorderedManuscriptSourceLabel L b m) (s : ℝ)
      (hs : s∈Icc (0:ℝ) 1) : ‖X x s‖≤P := by
    obtain ⟨h₁,h₂⟩ := disorderedManuscript_derivatives_bound K g hK hg.le s hs
    have hmd : 1≤(m:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
    have hmpos := zero_lt_one.trans_le hmd
    change ‖cutTermMatrix (disorderedManuscriptKd K s/(m:ℝ))
      (disorderedManuscriptGd g s/(m:ℝ)) x.1‖≤P
    apply (cutTerm_norm_le _ _ _).trans
    rw [abs_div,abs_div,abs_of_pos hmpos]
    exact max_le
      ((div_le_self (abs_nonneg _) hmd).trans (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left K g) (by norm_num))))
      ((div_le_self (abs_nonneg _) hmd).trans (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right K g) (by norm_num))))
  have hS (x : DisorderedManuscriptSourceLabel L b m) (s : ℝ) :
      X x s∈spinCutAlgebra (spinLightConeBall b (i x) r₀:Set _) := by
    apply exterior_spinCut_mono _ (disorderedManuscriptSource_support K g m x s)
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b (i x) y r₀).mpr
      (((mem_spinLightConeBall_iff_dist b (i x) y 2).mp hy).trans_le hr₂)
  have hH (x : DisorderedManuscriptSourceLabel L b m) (s : ℝ) :
      (X x s).IsHermitian := disorderedManuscriptSource_hermitian K g m x s
  have hKc : ContinuousOn Kp (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptK_deriv K s).continuousAt.continuousWithinAt
  have hgc : ContinuousOn gp (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptG_deriv g s).continuousAt.continuousWithinAt
  have hXc (x : DisorderedManuscriptSourceLabel L b m) : ContinuousOn (X x) (Icc (0:ℝ) 1) :=
    (disorderedManuscriptSource_continuous K g m x).continuousOn
  have hh (s : ℝ) (_ : s∈Icc (0:ℝ) 1) :
      HasDerivAt (fun u=>hamiltonian L b (Kp u) (gp u)) (∑x,X x s) s :=
    disorderedManuscriptSource_derivative K g m hm s
  refine ⟨?_,?_,?_⟩
  · intro s hs x
    exact (entropyFlowTFIMResidualOperator_summable L b (Kp s) (gp s) A c hc
      (i x) r₀ hr₂ (o x s) D E hD hE (hMix x s hs) (hAbs x s hs)).of_norm
  · intro s hs j x u v
    exact hPairs K g hK hg.le le_rfl s hs L b (i x) (o x s)
      (entropyFlowCenter_hermitian (q s) (hH x s))
      ((entropyFlowCenter_norm (q s)).trans (mul_le_mul_of_nonneg_left (hBound x s hs) (by positivity)))
      (entropyFlowCenter_mem_ball b (i x) r₀ (q s) (hS x s)) (hMix x s hs) (hAbs x s hs) j u v
  · exact hV L b Kp gp i X (disorderedManuscriptSource_siteCount m) hKc hgc
      (disorderedManuscript_parametersBound K g hK hg.le) hXc
      (fun x s hs=>⟨hH x s,hBound x s hs,hS x s⟩) hh hMix hAbs

end TFIMCKG
