module
public import TFIMCKG.ExteriorLRDuhamel
public import TFIMCKG.ExteriorLRPolynomialStep

/-! Actual operator forcing feeds the deterministic polynomial majorant.
All tests used in the inductive premise are original fixed supports,
although the bounded interacting observable is conjugated in time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def exteriorLRIncludedStrength {ι j : Type*} [DecidableEq ι]
    (X : Finset ι) (Z : j→Finset ι) (J : j→ℝ) (a : j) : ℝ :=
  if Disjoint X (Z a) then 0 else J a

theorem exterior_lr_integrate_finite_profile {j : Type*} [Fintype j]
    (J : j→ℝ) (p : ℕ→j→ℝ) (n : ℕ) (K t : ℝ) :
    let g s := 2*∑ a,J a*((∑ m∈Finset.range n,exteriorLRTimeCoeff m s*p m a)+
      exteriorLRTimeCoeff n s*K^n)
    (∫ s in (0:ℝ)..t,g s)=
      (∑ m∈Finset.range n,exteriorLRTimeCoeff (m+1) t*(∑ a,J a*p m a))+
      exteriorLRTimeCoeff (n+1) t*(K^n*∑ a,J a) := by
  intro g
  have hpoly (s : ℝ) : g s=
      (∑ m∈Finset.range n,(2*exteriorLRTimeCoeff m s)*(∑ a,J a*p m a))+
      (2*exteriorLRTimeCoeff n s)*(K^n*∑ a,J a) := by
    unfold g
    simp only [Finset.mul_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring
    · apply Finset.sum_congr rfl
      intro a _
      ring
  have hc (m : ℕ) : Continuous (fun s : ℝ=>2*exteriorLRTimeCoeff m s) := by
    unfold exteriorLRTimeCoeff
    fun_prop
  have h₁ : IntervalIntegrable
      (fun s=>∑ m∈Finset.range n,(2*exteriorLRTimeCoeff m s)*(∑ a,J a*p m a)) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun m _=>(hc m).mul continuous_const
  have h₂ : IntervalIntegrable
      (fun s=>(2*exteriorLRTimeCoeff n s)*(K^n*∑ a,J a)) volume 0 t :=
    ((hc n).mul continuous_const).intervalIntegrable _ _
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_finsetSum (f := fun m s =>
      (2*exteriorLRTimeCoeff m s)*(∑ a,J a*p m a))
    (fun m _=>((hc m).mul continuous_const).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const,exterior_lr_integrated_timeCoeff]

section Matrices
variable {n ι j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype ι] [DecidableEq ι] [Fintype j]

/-- An individual test receives the overlap-restricted forcing. The previous
Dyson iterate is needed only on the physical shell tests, not on
linear combinations after conjugation. -/
theorem exterior_lr_matrix_integrated_dyson_step
    (U T : ℝ→Matrix n n ℂ) (Φ : j→ℝ→Matrix n n ℂ)
    (X : Finset ι) (Z : j→Finset ι) (J : j→ℝ) (hJ : ∀a,0≤J a)
    (A B : Matrix n n ℂ) (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1)
    (hT : ∀s∈Icc (0:ℝ) 1,(T s)ᴴ=-T s)
    (hΦc : ∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1))
    (hΦs : ∀a,∀s∈Icc (0:ℝ) 1,(Φ a s)ᴴ=-Φ a s)
    (hLoc : ∀s∈Icc (0:ℝ) 1, exteriorLRComm A (T s)=
      exteriorLRComm A (∑ a,if Disjoint X (Z a) then 0 else Φ a s))
    (p : ℕ→j→ℝ) (N : ℕ) (K : ℝ) (hK : 0≤K) (hTotal : (∑a,J a)≤K)
    (hprev : ∀a,∀s∈Icc (0:ℝ) 1,‖exteriorLRComm (exteriorLRHeis (U s) (Φ a s)) B‖≤
      2*J a*‖B‖*((∑ m∈Finset.range N,exteriorLRTimeCoeff m s*p m a)+
        exteriorLRTimeCoeff N s*K^N))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let Jₓ := exteriorLRIncludedStrength X Z J
    ‖exteriorLRComm (exteriorLRHeis (U t) A) B‖≤‖exteriorLRComm A B‖+
      (2*‖A‖*‖B‖)*((∑ m∈Finset.range N,exteriorLRTimeCoeff (m+1) t*(∑ a,Jₓ a*p m a))+
        exteriorLRTimeCoeff (N+1) t*K^(N+1)) := by
  classical
  intro Jₓ
  let Ψ (a : j) (s : ℝ) := if Disjoint X (Z a) then 0 else Φ a s
  let Tₓ (s : ℝ) := ∑ a,Ψ a s
  let P (a : j) (s : ℝ) := (∑ m∈Finset.range N,exteriorLRTimeCoeff m s*p m a)+
        exteriorLRTimeCoeff N s*K^N
  let c := 2*‖A‖*‖B‖
  let g (s : ℝ) := 2*∑ a,Jₓ a*P a s
  have hTₓc : ContinuousOn Tₓ (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum
    intro a _
    by_cases ha : Disjoint X (Z a)
    · simpa [Ψ,ha] using (continuousOn_const :
        ContinuousOn (fun _ : ℝ=>(0:Matrix n n ℂ)) (Icc (0:ℝ) 1))
    · simpa [Ψ,ha] using hΦc a
  have hTₓs (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (Tₓ s)ᴴ=-Tₓ s := by
    unfold Tₓ
    rw [Matrix.conjTranspose_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : Disjoint X (Z a) <;> simp [Ψ,ha,hΦs a s hs]
  have hg : Continuous g := by
    unfold g
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro a _
    unfold P exteriorLRTimeCoeff
    fun_prop
  have hR (s : ℝ) (hs : s∈Icc (0:ℝ) t) :
      ‖exteriorLRComm (exteriorLRHeis (U s) A)
        (exteriorLRComm (exteriorLRHeis (U s) (Tₓ s)) B)‖≤c*g s := by
    have hs₀ : s∈Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2 hs
    have he : exteriorLRComm (exteriorLRHeis (U s) (Tₓ s)) B=
        ∑ a,exteriorLRComm (exteriorLRHeis (U s) (Ψ a s)) B := by
      simp only [Tₓ,exteriorLRHeis,exteriorLRComm,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib]
    have hpiece (a : j) : ‖exteriorLRComm (exteriorLRHeis (U s) (Ψ a s)) B‖≤
        (2*‖B‖)*(Jₓ a*P a s) := by
      by_cases ha : Disjoint X (Z a)
      · simp [Ψ, Jₓ,exteriorLRIncludedStrength,ha,exteriorLRHeis,exteriorLRComm]
      · simp only [Ψ,ha,if_false]
        apply (hprev a s hs₀).trans_eq
        simp [Jₓ,exteriorLRIncludedStrength,ha,P] <;> ring
    calc
      _ ≤ 2*‖A‖*‖exteriorLRComm (exteriorLRHeis (U s) (Tₓ s)) B‖ := by
        simpa only [exteriorLRHeis,exterior_lr_unitary_conjugation_norm _ _ (hUnit s hs₀).1]
          using exterior_lr_comm_norm (exteriorLRHeis (U s) A)
            (exteriorLRComm (exteriorLRHeis (U s) (Tₓ s)) B)
      _ ≤ (2*‖A‖)*(∑ a,(2*‖B‖)*(Jₓ a*P a s)) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _=>hpiece a))) (by positivity)
      _ = _ := by unfold c g; rw [←Finset.mul_sum]; ring
  have hD := exterior_lr_local_commutator_duhamel U T Tₓ A B hU0 hU
    (fun s hs=>(hUnit s hs).2) hT hTₓc hTₓs hLoc ht (fun s=>c*g s)
    ((hg.const_mul c).intervalIntegrable _ _) hR
  have hsum : (∑ a,Jₓ a)≤K := (Finset.sum_le_sum (fun a _=>by
    unfold Jₓ exteriorLRIncludedStrength; split <;> first | exact hJ _ | exact le_rfl)).trans hTotal
  rw [intervalIntegral.integral_const_mul, exterior_lr_integrate_finite_profile Jₓ p N K t] at hD
  apply hD.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (exterior_lr_timeCoeff_nonneg _ ht.1)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hK _)

end Matrices
end TFIMCKG
