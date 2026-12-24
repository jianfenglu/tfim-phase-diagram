module
public import TFIMCKG.ExteriorRegionalManuscriptVSuppliers
public import TFIMCKG.EntropyFlowExactTrajectory

/-! Exact Gibbs-vector tracking by the actual entropy V (not the
separate doubled U flow). The two former dynamical suppliers are
provided by the regional theorems, not restated as hypotheses. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem exterior_regional_manuscript_actual_V_trajectory {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ m r₀ : ℕ,0<m ∧ 4≤r₀ ∧ ∃ A : ℝ,0≤A ∧ ∀ (L : ℕ) (b : Boundary),
      let Kp := disorderedManuscriptK K
      let gp := disorderedManuscriptG g
      let i := disorderedManuscriptSourceAnchor (N:=L) (b:=b) m
      let X := disorderedManuscriptSource (N:=L) (b:=b) K g m
      let T s := entropyFlowTFIMExactGenerator L b (Kp s) (gp s) A i r₀ (fun x=>X x s)
      let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b (Kp s) (gp s))
        (hamiltonian_isHermitian L b (Kp s) (gp s)))
      ∃ V : ℝ→EntropyFlowSpinOp L,V 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
        HasDerivWithinAt V (T s*V s) (Icc 0 1) s ∧
          star (V s)*V s=1 ∧ V s*star (V s)=1 ∧ V s (Ω 0)=Ω s := by
  obtain ⟨m,r₀,hm,hr₄,A,c,D,E,hA,hc,hD,hE,hsupp⟩ :=
    exterior_regional_manuscript_actual_V_suppliers hK hg hC hξ hBG hDSS
  refine ⟨m,r₀,hm,hr₄,A,hA,?_⟩
  intro L b Kp gp i X T Ω
  let M := 3*max K g
  have hM : 0≤M := mul_nonneg (by norm_num) (hK.trans (le_max_left ..))
  have hBound (x : DisorderedManuscriptSourceLabel L b m) (s : ℝ)
      (hs : s∈Icc (0:ℝ) 1) : ‖X x s‖≤M := by
    obtain ⟨h₁,h₂⟩ := disorderedManuscript_derivatives_bound K g hK hg.le s hs
    have hmd : 1≤(m:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
    have hmpos := zero_lt_one.trans_le hmd
    change ‖cutTermMatrix (disorderedManuscriptKd K s/(m:ℝ))
      (disorderedManuscriptGd g s/(m:ℝ)) x.1‖≤M
    apply (cutTerm_norm_le _ _ _).trans
    rw [abs_div,abs_div,abs_of_pos hmpos]
    exact max_le
      ((div_le_self (abs_nonneg _) hmd).trans (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left K g) (by norm_num))))
      ((div_le_self (abs_nonneg _) hmd).trans (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right K g) (by norm_num))))
  have hKc : ContinuousOn Kp (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptK_deriv K s).continuousAt.continuousWithinAt
  have hgc : ContinuousOn gp (Icc (0:ℝ) 1) :=
    fun s _=>(disorderedManuscriptG_deriv g s).continuousAt.continuousWithinAt
  have hXc (x : DisorderedManuscriptSourceLabel L b m) : ContinuousOn (X x) (Icc (0:ℝ) 1) :=
    (disorderedManuscriptSource_continuous K g m x).continuousOn
  have hXh (x : DisorderedManuscriptSourceLabel L b m) (s : ℝ) (_ : s∈Icc (0:ℝ) 1) :
      (X x s).IsHermitian := disorderedManuscriptSource_hermitian K g m x s
  have hh (s : ℝ) (_ : s∈Icc (0:ℝ) 1) :
      HasDerivAt (fun u=>hamiltonian L b (Kp u) (gp u)) (∑ x, X x s) s :=
    disorderedManuscriptSource_derivative K g m hm s
  exact entropyFlowTFIM_exact_trajectory L b Kp gp A c hc i r₀
    ((by decide : 2≤4).trans hr₄) X hKc hgc hXc hXh hh D E M hD hE hM hBound
    (hsupp L b).1 (hsupp L b).2

end TFIMCKG
