module
public import TFIMCKG.EntropyFlowUniformRotationPower
public import TFIMCKG.EntropyFlowUniformResidualSeriesCut
public import TFIMCKG.EntropyFlowCanonicalPairedCut
public import TFIMCKG.EntropyFlowProductTesters

/-! Actual trajectory, path-uniform polynomial locality and reverse
product frame of the entropy unitary V, under the independently specified
physical relaxation and absorption of the manuscript. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem entropyFlowEuclideanRotation_sum {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype q] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : q→Matrix n n ℂ) :
    entropyFlowEuclideanRotation (entropyFlowRotation hQ (∑x,X x)) =
      ∑x,entropyFlowEuclideanRotation (entropyFlowRotation hQ (X x)) := by
  have he : entropyFlowRotation hQ (∑x,X x)=∑x,entropyFlowRotation hQ (X x) :=
    bohrMultiplier_sum_input hQ _ _
  rw [he]
  ext1 z
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  rw [sum_apply,entropyFlowEuclideanRotation_apply,Matrix.sum_mul,Matrix.mul_sum,←Finset.sum_sub_distrib,map_sum]
  exact Finset.sum_congr rfl fun i _ => (entropyFlowEuclideanRotation_apply _ _).symm

set_option maxHeartbeats 800000 in
theorem entropyFlowTFIM_actual_trajectory_with_locality
    (M A c D E P : ℝ) (hM : 0≤M) (hc : 0<c) (hD : 0≤D) (hE : 0≤E) (hP : 0≤P)
    (m r₀ : ℕ) (hr₀ : 2≤r₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℕ) (b : Boundary) (K g : ℝ→ℝ) {q : Type} [Fintype q]
      (i : q→Site L) (X : q→ℝ→SpinCutMatrix (Site L)),
    (∀v,(Finset.univ.filter (fun x:q=>i x=v)).card≤m) →
    ContinuousOn K (Icc (0:ℝ) 1) → ContinuousOn g (Icc (0:ℝ) 1) →
    (∀s∈Icc (0:ℝ) 1,max |K s| |g s|≤M) →
    (∀x,ContinuousOn (X x) (Icc (0:ℝ) 1)) →
    (∀x s,s∈Icc (0:ℝ) 1 → (X x s).IsHermitian ∧ ‖X x s‖≤P ∧
      X x s∈spinCutAlgebra (spinLightConeBall b (i x) r₀:Set _)) →
    (∀s∈Icc (0:ℝ) 1,HasDerivAt (fun u=>hamiltonian L b (K u) (g u)) (∑x,X x s) s) →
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
      (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt V (T s*V s) (Icc 0 1) s ∧
        star (V s)*V s=1 ∧ V s*star (V s)=1 ∧ V s (Ω 0)=Ω s) ∧
      entropyFlowLRBothPolynomial L b V C := by
  obtain ⟨C₁,hC₁,hResidual⟩ := entropyFlow_uniform_residual_series_power16 M A c D E (2*P)
    hM hc hD hE (by positivity) r₀ hr₀
  obtain ⟨C₂,hC₂,hRot⟩ := entropyFlow_uniform_rotation_power16 M P hM hP r₀ (by omega)
  let C₀ := 2*(C₁+C₂)
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  obtain ⟨C,hC,hLR⟩ := entropyFlow_tfim_lr_polynomial_both m C₀ hC₀
  refine ⟨C,hC,?_⟩
  intro L b K g q _ i X hMult hK hg hKg hX hXloc hDer Q hQ o R Φ T Ω hMix hAbs
  have hXH x s hs := (hXloc x s hs).1
  have hXn x s hs := (hXloc x s hs).2.1
  have hXS x s hs := (hXloc x s hs).2.2
  obtain ⟨V,hV0,hV⟩ := entropyFlowTFIM_exact_trajectory L b K g A c hc i r₀ hr₀ X hK hg
    hX hXH hDer D E P hD hE hP hXn hMix hAbs
  refine ⟨V,hV0,hV,?_⟩
  let Z (x : q) (s : ℝ) : EntropyFlowSpinOp L := ∑' j,entropyFlowTFIMResidualOperator L b (K s) (g s) A (i x) r₀ j (o x s)
  let W (x : q) (s : ℝ) : EntropyFlowSpinOp L := entropyFlowEuclideanRotation (entropyFlowRotation (hQ s) (X x s))
  let Tx (x : q) (s : ℝ) : EntropyFlowSpinOp L := Z x s+W x s
  have he (s : ℝ) : T s=∑x,Tx x s := by
    change (∑x,Z x s) + entropyFlowEuclideanRotation (entropyFlowRotation (hQ s) (∑x,X x s))=_
    rw [entropyFlowEuclideanRotation_sum (hQ s) (fun x=>X x s)]
    exact (Finset.sum_add_distrib).symm
  have hQc : ContinuousOn Q (Icc (0:ℝ) 1) := fun s hs=>(hDer s hs).continuousAt.continuousWithinAt
  have hOn x s hs : ‖o x s‖≤2*P :=
    (entropyFlowCenter_norm (hQ s)).trans (mul_le_mul_of_nonneg_left (hXn x s hs) (by norm_num))
  have hOloc x s hs : o x s∈spinCutAlgebra (spinLightConeBall b (i x) r₀:Set _) :=
    entropyFlowCenter_mem_ball b (i x) r₀ (hQ s) (hXS x s hs)
  have hTxc x : ContinuousOn (Tx x) (Icc (0:ℝ) 1) :=
    (entropyFlowTFIMResidualSeries_continuous_on L b K g A c hc (i x) r₀ hr₀ (o x)
      (entropyFlowCenter_continuous_on Q (X x) hQ hQc (hX x)) hK hg D E (2*P)
      hD hE (by positivity) (hOn x) (hMix x) (hAbs x)).add
      (entropyFlowEuclideanRotation_path_continuous_on Q (X x) hQ hQc (hX x))
  have hTxs (x : q) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (Tx x s)=-Tx x s := by
    change star (Z x s+W x s)=-(Z x s+W x s)
    have hZ : star (Z x s)=-Z x s := entropyFlowTFIMResidualSeries_skew L b (K s) (g s) A (i x) r₀ (o x s)
      (entropyFlowCenter_hermitian (hQ s) (hXH x s hs))
    have hW : star (W x s)=-W x s := entropyFlowEuclideanRotation_skew _
      (entropyFlowRotation_skew (hQ s) (hXH x s hs))
    have hh : star (Z x s+W x s)=star (Z x s)+star (W x s) :=
      map_add ContinuousLinearMap.adjoint (Z x s) (W x s)
    rw [hh,hZ,hW,neg_add]
  let U (x : q) (ℓ : ℕ) (s : ℝ) : EntropyFlowSpinOp L := if ℓ=0 then 0 else
    entropyFlowPairedCutLinear (spinLightConeBall b (i x) ℓ) (Tx x s)
  have hUc x ℓ : ContinuousOn (U x ℓ) (Icc (0:ℝ) 1) := by
    by_cases hh : ℓ=0
    · simpa [U,hh] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(0:EntropyFlowSpinOp L)) (Icc (0:ℝ) 1))
    · simpa only [U,ite_eq_right hh,Function.comp_def] using
        (entropyFlowPairedCutLinear_continuous (spinLightConeBall b (i x) ℓ)).comp_continuousOn (hTxc x)
  have hUs (x : q) (ℓ : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (U x ℓ s)=-U x ℓ s := by
    by_cases hh : ℓ=0
    · have hZ : star (0:EntropyFlowSpinOp L)=0 := map_zero ContinuousLinearMap.adjoint
      simpa only [U,ite_eq_left hh,neg_zero] using hZ
    · simp only [U,ite_eq_right hh,entropyFlowPairedCutLinear_star,hTxs x s hs,map_neg]
  have hUl x ℓ s : exteriorDoubledLocalCLM (spinLightConeBall b (i x) ℓ:Set _) (U x ℓ s) := by
    by_cases hh : ℓ=0
    · simp only [U,ite_eq_left hh]
      refine ⟨(0:Module.End ℂ (SpinCutMatrix (Site L))),
        (spinDoubledAlgebra (spinLightConeBall b (i x) ℓ : Set (Site L))).zero_mem,?_⟩
      intro Y
      simp only [zero_apply,LinearMap.zero_apply,map_zero]
    · simpa only [U,ite_eq_right hh,entropyFlowPairedCutLinear_apply] using
        exterior_lr_paired_twirl_supported (spinLightConeBall b (i x) ℓ) (Tx x s)
  have hUn (x : q) (ℓ : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖Tx x s-U x ℓ s‖≤C₀*entropyFlowLRWeight 16 (ℓ:ℝ) := by
    obtain ⟨Zc,hZc,hZ0,hZn⟩ := hResidual (K s) (g s) (hKg s hs) L b (i x) (o x s)
      (hOn x s hs) (hOloc x s hs) (hMix x s hs) (hAbs x s hs) ℓ
    obtain ⟨Wc,hWc,hW0,hWn⟩ := hRot (K s) (g s) (hKg s hs) L b (i x) (X x s)
      (hXn x s hs) (hXS x s hs) ℓ
    let B : EntropyFlowSpinOp L := Zc+Wc
    have hB : exteriorDoubledLocalCLM (spinLightConeBall b (i x) ℓ : Set (Site L)) B := exterior_doubled_local_clm_add hZc hWc
    have hN : ‖Tx x s-B‖≤(C₁+C₂)*entropyFlowLRWeight 16 (ℓ:ℝ) := by
      have hh : Tx x s-B=(Z x s-Zc)+(W x s-Wc) := by unfold Tx B; abel
      rw [hh,add_mul]
      exact (norm_add_le (Z x s-Zc) (W x s-Wc)).trans (add_le_add hZn hWn)
    have hb : 0≤(C₁+C₂)*entropyFlowLRWeight 16 (ℓ:ℝ) := mul_nonneg (add_nonneg hC₁ hC₂)
      (entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _))
    by_cases hh : ℓ=0
    · have he : U x ℓ s=B := by simp [U,hh,B,hZ0 hh,hW0 hh]
      rw [he]
      exact hN.trans (by
        change _ ≤ (2*(C₁+C₂))*entropyFlowLRWeight 16 (ℓ:ℝ)
        rw [mul_assoc]
        linarith)
    · unfold U
      rw [ite_eq_right hh]
      exact (entropyFlowPairedCutLinear_error (spinLightConeBall b (i x) ℓ) (Tx x s) B hB).trans
        ((mul_le_mul_of_nonneg_left hN (by norm_num)).trans_eq (by unfold C₀; ring))
  exact hLR L b i V Tx U hMult hV0
    (fun s hs=>by rw [←he s]; exact (hV s hs).1)
    (fun s hs=>⟨(hV s hs).2.1,(hV s hs).2.2.1⟩)
    hTxc hTxs (fun x s=>by simp [U]) hUc hUs (fun x ℓ s _=>hUl x ℓ s) hUn

end TFIMCKG
