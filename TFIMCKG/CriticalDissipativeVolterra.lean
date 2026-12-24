module
public import TFIMCKG.CriticalDissipativeShellWeights
public import TFIMCKG.RegionalDuhamel

/-! Contractive-complement Duhamel recursion, as a statement about
operators on a complex Banach space. The complement is the only
semigroup for which contraction is used. Signed shells are permitted
and are not assumed to generate a Markov or contractive flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory NormedSpace
open scoped Classical Topology BigOperators Interval

variable {E α ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev CriticalDissipativeEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E→L[ℂ]E

private theorem criticalDissipativeVolterra_path_deriv
    (D R M : CriticalDissipativeEnd E) (hMR : Commute M R) (B : E) (t s : ℝ) :
    HasDerivAt (fun u=>((exp ((t-u) • R))*M*(exp (u • D))) B)
      ((exp ((t-s) • R)*M*(D-R)*exp (s • D)) B) s := by
  let U (u : ℝ) := exp ((t-u) • R)
  let V (u : ℝ) := exp (u • D)
  have hU : HasDerivAt U (-(U s*R)) s := by
    simpa only [U,Function.comp_def,neg_one_smul] using
      (hasDerivAt_exp_smul_const R (t-s)).scomp s ((hasDerivAt_id s).const_sub t)
  have hV : HasDerivAt V (D*V s) s := hasDerivAt_exp_smul_const' D s
  have hh := (hU.mul_const M).mul hV
  have hEq : (-(U s*R))*M*V s+(U s*M)*(D*V s)=U s*M*(D-R)*V s := by
    have hc : U s*R*M=U s*M*R := by simp only [mul_assoc,hMR.symm.eq]
    simp only [neg_mul,hc]
    noncomm_ring
  rw [hEq] at hh
  exact ((ContinuousLinearMap.apply ℂ E B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hh

theorem criticalDissipativeVolterra_recursion
    (D R M : CriticalDissipativeEnd E) (B : E) (N : Finset α)
    (Δ T : α→CriticalDissipativeEnd E)
    (hMR : Commute M R) (hR : ∀ s : ℝ,0≤s → ‖exp (s • R)‖≤1)
    (hSplit : D-R=∑ j∈N,Δ j) (hFactor : ∀ j∈N,Δ j*T j=Δ j)
    (t : ℝ) (ht : 0≤t) :
    ‖M (exp (t • D) B)‖ ≤ ‖M B‖+
      ∑ j∈N,(‖M‖*‖Δ j‖)*∫ s in (0:ℝ)..t,‖T j (exp (s • D) B)‖ := by
  let V (s : ℝ) := exp (s • D)
  let F (s : ℝ) := (exp ((t-s) • R)*M*V s) B
  let c (j : α) (s : ℝ) := ‖T j (V s B)‖
  have hc (j : α) : Continuous (c j) := by
    have hV : Continuous V := continuous_iff_continuousAt.2 fun s=>
      (hasDerivAt_exp_smul_const D s).continuousAt
    exact ((T j).continuous.comp ((ContinuousLinearMap.apply ℂ E B).continuous.comp hV)).norm
  have hd (s : ℝ) : HasDerivAt F ((exp ((t-s) • R)*M*(D-R)*V s) B) s :=
    criticalDissipativeVolterra_path_deriv D R M hMR B t s
  let P (s : ℝ) := ∑ j∈N,(‖M‖*‖Δ j‖)*c j s
  have hPc : Continuous P :=
    continuous_finsetSum N fun j _=>continuous_const.mul (hc j)
  have hMove : ‖F t-F 0‖≤∫ s in (0:ℝ)..t,P s := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
    · exact (continuous_iff_continuousAt.2 fun s=>(hd s).continuousAt).continuousOn
    · exact fun s _=>(hd s).differentiableAt.differentiableWithinAt
    · filter_upwards [] with s hs
      rw [(hd s).deriv]
      change ‖exp ((t-s) • R) (M ((D-R) (V s B)))‖≤P s
      have hTail : ‖(D-R) (V s B)‖≤∑ j∈N,‖Δ j‖*c j s := by
        rw [hSplit,sum_apply]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        have he : Δ j (T j (V s B))=Δ j (V s B) :=
          DFunLike.congr_fun (hFactor j hj) (V s B)
        rw [←he]
        exact (Δ j).le_opNorm _
      calc
        _ ≤ ‖exp ((t-s) • R)‖*‖M ((D-R) (V s B))‖ := (exp ((t-s) • R)).le_opNorm _
        _ ≤ ‖M ((D-R) (V s B))‖ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hR (t-s) (sub_nonneg.mpr hs.2.le)) (norm_nonneg _)
        _ ≤ ‖M‖*‖(D-R) (V s B)‖ := M.le_opNorm _
        _ ≤ ‖M‖*(∑ j∈N,‖Δ j‖*c j s) := mul_le_mul_of_nonneg_left hTail (norm_nonneg _)
        _ = P s := by unfold P; rw [Finset.mul_sum]; simp only [mul_assoc]
    · exact hPc.intervalIntegrable _ _
  have hI : (∫ s in (0:ℝ)..t,P s)=
      ∑ j∈N,(‖M‖*‖Δ j‖)*∫ s in (0:ℝ)..t,c j s := by
    unfold P
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuous_const.mul (hc j)).intervalIntegrable _ _
  have hFt : F t=M (V t B) := by simp [F,mul_apply_eq_comp]
  have hF0 : F 0=exp (t • R) (M B) := by simp [F,V,mul_apply_eq_comp]
  have hF0n : ‖F 0‖≤‖M B‖ := by
    rw [hF0]
    exact ((exp (t • R)).le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg (M B)))
  calc
    ‖M (V t B)‖ = ‖(F t-F 0)+F 0‖ := by rw [sub_add_cancel,hFt]
    _ ≤ ‖F t-F 0‖+‖F 0‖ := norm_add_le _ _
    _ ≤ (∫ s in (0:ℝ)..t,P s)+‖M B‖ := add_le_add hMove hF0n
    _ = _ := by rw [add_comm,hI]

/-- Direct scalar-to-dynamical bridge. The positive row rate is twice
the signed-shell norm. The only required contractions are the honest
complement generators R, and no norm of the full generator is charged. -/
theorem criticalDissipativeInfluence_of_contractive_complements
    {V : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (D : CriticalDissipativeEnd E) (M R : ι→CriticalDissipativeEnd E)
    (Δ : α→CriticalDissipativeEnd E) (target : α→ι)
    (X : ι→Finset V) (hX : ∀ i,(X i).Nonempty)
    (r : V→ℝ) (μ κ : ℝ) (hμ : 0≤μ) (hκ : 0≤κ)
    (d : α→ℝ)
    (hD : ∀ j x,x∈X (target j) → ∀y∈X (target j),r x-r y≤d j)
    (hRows : ∀x,∑ j,(if x∈X (target j) then
      (2*‖Δ j‖)*((X (target j)).card:ℝ)*Real.exp (μ*d j) else 0)≤κ)
    (B : E) (Y : Finset V) (hr : ∀x∈Y,r x=0)
    (hInit : ∀ i,Disjoint (X i) Y → M i B=0) (hM : ∀i,‖M i‖≤2)
    (hComm : ∀i,Commute (M i) (R i))
    (hContract : ∀i (t : ℝ),0≤t → ‖exp (t • R i)‖≤1)
    (hSplit : ∀i,D-R i=∑ j∈(Finset.univ.filter fun j=>¬Disjoint (X i) (X (target j))),Δ j)
    (hFactor : ∀j,Δ j*M (target j)=Δ j)
    (i : ι) (t : ℝ) (ht : 0≤t) :
    ‖M i (exp (t • D) B)‖≤(2*‖B‖)*criticalDissipativeWeight r μ (X i)*Real.exp (κ*t) := by
  let b (i : ι) (s : ℝ) := ‖M i (exp (s • D) B)‖
  have hCont (i : ι) : Continuous (b i) := by
    have hE : Continuous (fun s : ℝ=>exp (s • D)) :=
      continuous_iff_continuousAt.2 fun s=>(hasDerivAt_exp_smul_const D s).continuousAt
    exact ((M i).continuous.comp ((ContinuousLinearMap.apply ℂ E B).continuous.comp hE)).norm
  have h0 (i : ι) : b i 0≤ (if Disjoint (X i) Y then 0 else 2*‖B‖) := by
    simp only [b,zero_smul,exp_zero,one_apply_eq_self]
    split
    · rename_i h
      rw [hInit i h,norm_zero]
    · exact ((M i).le_opNorm B).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg B))
  have hRec (i : ι) (s : ℝ) (hs : 0≤s) :
      b i s≤b i 0+∑ j,criticalDissipativeOverlapCoeff (X i) (X (target j)) (2*‖Δ j‖)*
        ∫ u in (0:ℝ)..s,b (target j) u := by
    let N := Finset.univ.filter (fun j=>¬Disjoint (X i) (X (target j)))
    have hV := criticalDissipativeVolterra_recursion D (R i) (M i) B N Δ
      (M∘target) (hComm i) (hContract i) (hSplit i) (fun j _=>hFactor j) s hs
    simp only [N,Finset.sum_filter,Function.comp_apply] at hV
    have hSum : (∑ j,if ¬Disjoint (X i) (X (target j)) then
        (‖M i‖*‖Δ j‖)*(∫ u in (0:ℝ)..s,b (target j) u) else 0)≤
        ∑ j,criticalDissipativeOverlapCoeff (X i) (X (target j)) (2*‖Δ j‖)*
          ∫ u in (0:ℝ)..s,b (target j) u := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : Disjoint (X i) (X (target j))
      · simp [criticalDissipativeOverlapCoeff,h]
      · simp only [h,not_false_eq_true,ite_true,criticalDissipativeOverlapCoeff,ite_false]
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
        exact intervalIntegral.integral_nonneg hs (fun _ _=>norm_nonneg _)
    exact hV.trans (by
      simpa only [b,zero_smul,exp_zero,one_apply_eq_self] using add_le_add (le_refl (‖M i B‖)) hSum)
  exact criticalDissipative_overlap_influence_bound X hX target r μ κ (2*‖B‖) hμ hκ
    (by positivity) (fun j=>2*‖Δ j‖) d (fun j=>by positivity) hD hRows Y hr b
    hCont (fun _ _=>norm_nonneg _) h0 hRec i t ht

end TFIMCKG
