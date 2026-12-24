module
public import TFIMCKG.EntropyFlowExactResidualAction

/-! Exact V-path assembly using the verified all-input residual continuity.
The relaxation and nested physical absorption are supplied explicitly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem entropyFlow_exteriorMultiplier_adjoint (side : Bool) (B : Matrix n n ℂ) :
    star (exteriorMultiplier side B)=exteriorMultiplier side Bᴴ := by
  ext1 z
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  apply ext_inner_left ℂ
  intro x
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    exteriorMultiplier_apply,exteriorMultiplier_apply,gaussianVectorize_inner,gaussianVectorize_inner]
  cases side
  · simp only [Bool.false_eq_true,ite_false,gaussianHSPairing,Matrix.conjTranspose_mul,
        Matrix.trace_mul_comm Bᴴ,mul_assoc]
  · simp only [ite_true,gaussianHSPairing,Matrix.conjTranspose_mul,mul_assoc]

theorem entropyFlowEuclideanRotation_skew (B : Matrix n n ℂ) (h : Bᴴ=-B) :
    star (entropyFlowEuclideanRotation B)=-entropyFlowEuclideanRotation B := by
  have hn (side : Bool) : exteriorMultiplier side (-B)=-exteriorMultiplier side B := by
    ext1 z
    obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
    cases side <;> simp [exteriorMultiplier_apply,map_neg]
  unfold entropyFlowEuclideanRotation
  rw [show star (exteriorMultiplier true B-exteriorMultiplier false B)=
      star (exteriorMultiplier true B)-star (exteriorMultiplier false B) from
        map_sub ContinuousLinearMap.adjoint _ _,
      entropyFlow_exteriorMultiplier_adjoint,entropyFlow_exteriorMultiplier_adjoint,h,
      hn true,hn false]
  abel

def entropyFlowTFIMExactGenerator (L : ℕ) (b : Boundary) (K g A : ℝ) {q : Type*} [Fintype q]
    (i : q→Site L) (r₀ : ℕ) (X : q→SpinCutMatrix (Site L)) : EntropyFlowSpinOp L :=
  let hQ := hamiltonian_isHermitian L b K g
  (∑x, (∑'j, entropyFlowTFIMResidualOperator L b K g A (i x) r₀ j (entropyFlowCenter hQ (X x))))+
    entropyFlowEuclideanRotation (entropyFlowRotation hQ (∑x,X x))

set_option maxHeartbeats 1800000 in
theorem entropyFlowTFIM_exact_trajectory
    (L : ℕ) (b : Boundary) (K g : ℝ→ℝ) (A c : ℝ) (hc : 0<c)
    {q : Type*} [Fintype q] (i : q→Site L) (r₀ : ℕ) (hr : 2≤r₀)
    (X : q→ℝ→SpinCutMatrix (Site L))
    (hK : ContinuousOn K (Icc (0:ℝ) 1)) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hX : ∀x,ContinuousOn (X x) (Icc (0:ℝ) 1))
    (hXH : ∀x s,s∈Icc (0:ℝ) 1 → (X x s).IsHermitian)
    (hDeri : ∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun u=>hamiltonian L b (K u) (g u)) (∑x,X x s) s)
    (D E M : ℝ) (hD : 0≤D) (hE : 0≤E) (hM : 0≤M)
    (hBound : ∀x s,s∈Icc (0:ℝ) 1 → ‖X x s‖≤M) :
    let Q s := hamiltonian L b (K s) (g s)
    let hQ s := hamiltonian_isHermitian L b (K s) (g s)
    let o x s := entropyFlowCenter (hQ s) (X x s)
    let R := regionalExpansionScale r₀
    let Φ x s j := (regionalResidualChannel b (K s) (g s) A (i x) r₀ j :
      SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let T s := entropyFlowTFIMExactGenerator L b (K s) (g s) A i r₀ (fun x=>X x s)
    let Ω s := gaussianVectorizeEquiv _ (gibbsSqrt (Q s) (hQ s))
    (∀x s,s∈Icc (0:ℝ) 1 → ∀j,‖Φ x s j (o x s)‖≤D*Real.exp (-c*(R j:ℝ))) →
    (∀x s,s∈Icc (0:ℝ) 1 → ∀j k,k<j → ∀Y,
      ‖Φ x s j (Φ x s k Y)-Φ x s j Y‖≤E*Real.exp (-c*(R j:ℝ))*‖Y‖) →
    ∃ V : ℝ→EntropyFlowSpinOp L, V 0=1 ∧
      ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt V (T s*V s) (Icc 0 1) s ∧
        star (V s)*V s=1 ∧ V s*star (V s)=1 ∧ V s (Ω 0)=Ω s := by
  intro Q hQ o R Φ T Ω hMix hAbs
  let S (x : q) (s : ℝ) := ∑' j,entropyFlowTFIMResidualOperator L b (K s) (g s) A (i x) r₀ j (o x s)
  let W (s : ℝ) := entropyFlowRotation (hQ s) (∑x,X x s)
  have hQc : ContinuousOn Q (Icc (0:ℝ) 1) :=
    fun s hs=>(hDeri s hs).continuousAt.continuousWithinAt
  have hOc (x : q) : ContinuousOn (o x) (Icc (0:ℝ) 1) :=
    entropyFlowCenter_continuous_on Q (X x) hQ hQc (hX x)
  have hSc (x : q) : ContinuousOn (S x) (Icc (0:ℝ) 1) :=
    entropyFlowTFIMResidualSeries_continuous_on L b K g A c hc (i x) r₀ hr (o x)
      (hOc x) hK hg D E (2*M) hD hE (by positivity)
      (fun s hs=>(entropyFlowCenter_norm (hQ s)).trans
        (mul_le_mul_of_nonneg_left (hBound x s hs) (by norm_num))) (hMix x) (hAbs x)
  have hWc : ContinuousOn (fun s=>entropyFlowEuclideanRotation (W s)) (Icc (0:ℝ) 1) :=
    entropyFlowEuclideanRotation_path_continuous_on Q (fun s=>∑x,X x s) hQ hQc
      (continuousOn_finsetSum _ fun x _=>hX x)
  have hTc : ContinuousOn T (Icc (0:ℝ) 1) :=
    (continuousOn_finsetSum _ fun x _=>hSc x).add hWc
  have hTs (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (T s)=-T s := by
    have hS (x : q) : star (S x s)=-S x s :=
      entropyFlowTFIMResidualSeries_skew L b (K s) (g s) A (i x) r₀ (o x s)
        (entropyFlowCenter_hermitian (hQ s) (hXH x s hs))
    have hXsum : (∑x,X x s).IsHermitian := by
      change (∑x,X x s)ᴴ=_
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun x _=>(hXH x s hs).eq
    have hW := entropyFlowEuclideanRotation_skew (W s) (entropyFlowRotation_skew (hQ s) hXsum)
    change star ((∑x,S x s)+entropyFlowEuclideanRotation (W s))=_
    rw [show star ((∑x,S x s)+entropyFlowEuclideanRotation (W s))=
        star (∑x,S x s)+star (entropyFlowEuclideanRotation (W s)) from
      map_add ContinuousLinearMap.adjoint _ _,
      show star (∑x,S x s)=∑x,star (S x s) from map_sum ContinuousLinearMap.adjoint _ _,hW]
    have he : (∑x,star (S x s))=∑x,-S x s := Finset.sum_congr rfl fun x _=>hS x
    rw [he,Finset.sum_neg_distrib]
    exact (neg_add _ _).symm
  refine exterior_skew_flow_tracks_vector T Ω hTc hTs fun s hs=>?_
  have h := entropyFlowRootDerivative_split Q hQ (fun x=>X x s) s (hDeri s hs)
  apply h.hasDerivWithinAt.congr_deriv
  let O := gibbsSqrt (Q s) (hQ s)
  let G := gibbsFourthRoot (Q s) (hQ s)
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  let a (x : q) := (-1/2:ℂ) • (G*o x s*G)
  let d := W s*O-O*W s
  change v ((∑x,a x)+d)=((∑x,S x s)+entropyFlowEuclideanRotation (W s)) (v O)
  rw [add_apply,sum_apply]
  have hrot : entropyFlowEuclideanRotation (W s) (v O)=v d :=
    entropyFlowEuclideanRotation_apply (W s) O
  have hroot (x : q) : S x s (v O)=v (a x) :=
    entropyFlowTFIMResidualSeries_on_root L b (K s) (g s) A c hc
      (i x) r₀ hr (o x s) D E hD hE (hMix x s hs) (hAbs x s hs)
  have hsum : (∑x,S x s (v O))=∑x,v (a x) := Finset.sum_congr rfl fun x _=>hroot x
  rw [hrot,hsum,map_add,map_sum]

end TFIMCKG
