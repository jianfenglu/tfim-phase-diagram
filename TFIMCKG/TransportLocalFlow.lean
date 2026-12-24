module
public import TFIMCKG.TransportFlowIdentities
public import Mathlib.Analysis.ODE.ExistUnique

/-! Short-time existence for a norm-bounded time-dependent purification
transport generator, with exact unitary tracking on the closed step. -/
@[expose] public noncomputable section
namespace TFIMCKG

open Set Metric
open scoped NNReal Topology

theorem transportLocalFlow_exists {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormOneClass A] (T : ℝ → A) (hT : Continuous T)
    (K : ℝ≥0) (hK : ∀ t, ‖T t‖ ≤ K) (t₀ : ℝ) :
    let ε : ℝ := 1 / (2*(K:ℝ)+1)
    ∃ U : ℝ → A, U t₀ = 1 ∧ ∀ t ∈ Icc t₀ (t₀+ε),
      HasDerivWithinAt U (T t * U t) (Icc t₀ (t₀+ε)) t := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  let t₁ : Icc t₀ (t₀+ε) := ⟨t₀, le_rfl, by linarith⟩
  let a : ℝ≥0 := 1
  let C : ℝ≥0 := 2*K
  let f : ℝ → A → A := fun t y => T t*y
  have hPL : IsPicardLindelof f t₁ 1 a 0 C K := by
    constructor
    · intro t _
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [f,dist_eq_norm,←mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
    · intro x _
      exact (hT.mul continuous_const).continuousOn
    · intro t _ x hx
      have hxn : ‖x‖ ≤ 2 := by
        have h := mem_closedBall.mp hx
        rw [dist_eq_norm] at h
        have hh := (norm_sub_le (x-1) (-1 : A))
        have hh' : x-1 - -1 = x := by abel
        rw [hh',norm_neg,norm_one] at hh
        change ‖x-1‖ ≤ 1 at h
        linarith
      exact (norm_mul_le _ _).trans (by
        change ‖T t‖*‖x‖ ≤ (2*(K:ℝ))
        have hh := mul_le_mul (hK t) hxn (norm_nonneg _) K.property
        linarith)
    · change (2*(K:ℝ))*max (t₀+ε-t₀) (t₀-t₀) ≤ (a:ℝ)-0
      rw [add_sub_cancel_left,sub_self,max_eq_left hε.le]
      dsimp [a, ε]
      have hc : 0 < 2*(K:ℝ)+1 := by positivity
      rw [sub_zero]
      rw [mul_one_div]
      exact (div_le_one hc).mpr (by linarith)
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hPL

/-- On any closed interval, the product of the adjoint flow with a
second solution is constant, including both endpoints. -/
theorem transportLocalFlow_pullback {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] [ContinuousStar A] (U T ψ : ℝ → A)
    {a b : ℝ} {t : ℝ} (ht : t ∈ Icc a b)
    (hT : ∀ s ∈ Icc a b, star (T s) = -T s)
    (hU : ∀ s ∈ Icc a b, HasDerivWithinAt U (T s * U s) (Icc a b) s)
    (hψ : ∀ s ∈ Icc a b, HasDerivWithinAt ψ (T s * ψ s) (Icc a b) s)
    (hinit : U a = 1) : star (U t) * ψ t = ψ a := by
  let F (s : ℝ) := star (U s) * ψ s
  have hF (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt F 0 (Icc a b) s := by
    have h := ((hU s hs).star).mul (hψ s hs)
    have he : star (T s * U s) * ψ s + star (U s) * (T s * ψ s) = 0 := by
      rw [star_mul,hT s hs]
      noncomm_ring
    exact he ▸ h
  have hc : ContinuousOn F (Icc a b) := fun s hs => (hF s hs).continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc (fun s hs =>
    (hF s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht
  change star (U t) * ψ t = star (U a) * ψ a at he
  simpa [hinit] using he

theorem transportLocalFlow_left_isometry {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] [ContinuousStar A] (U T : ℝ → A)
    {a b : ℝ} {t : ℝ} (ht : t ∈ Icc a b)
    (hT : ∀ s ∈ Icc a b, star (T s) = -T s)
    (hU : ∀ s ∈ Icc a b, HasDerivWithinAt U (T s * U s) (Icc a b) s)
    (hinit : U a = 1) : star (U t) * U t = 1 := by
  rw [transportLocalFlow_pullback U T U ht hT hU hU hinit,hinit]

theorem transportLocalFlow_glue {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (T U V : ℝ → A) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hU : ∀ s ∈ Icc a b, HasDerivWithinAt U (T s * U s) (Icc a b) s)
    (hV : ∀ s ∈ Icc b c, HasDerivWithinAt V (T s * V s) (Icc b c) s)
    (hV₀ : V b = 1) :
    ∃ F : ℝ → A, F a = U a ∧ ∀ s ∈ Icc a c,
      HasDerivWithinAt F (T s * F s) (Icc a c) s := by
  let F (s : ℝ) := if s ≤ b then U s else V s * U b
  have hL : ∀ s ∈ Icc a b, F s = U s := fun s hs => ite_eq_left hs.2
  have hR : ∀ s ∈ Icc b c, F s = V s * U b := by
    intro s hs
    by_cases hsb : s ≤ b
    · obtain rfl : s = b := le_antisymm hsb hs.1
      simp [F,hV₀]
    · exact ite_eq_right hsb
  refine ⟨F,hL a ⟨le_rfl,hab⟩,?_⟩
  intro s _
  have hLeft : HasDerivWithinAt F (T s * F s) (Icc a b) s := by
    by_cases hs : s ∈ Icc a b
    · rw [hL s hs]
      exact (hU s hs).congr_of_mem hL hs
    · have hb : 𝓝[Icc a b] s = ⊥ :=
        notMem_closure_iff_nhdsWithin_eq_bot.mp (by simpa only [isClosed_Icc.closure_eq] using hs)
      rw [hasDerivWithinAt_iff_isLittleO,hb]
      simp
  have hRight : HasDerivWithinAt F (T s * F s) (Icc b c) s := by
    by_cases hs : s ∈ Icc b c
    · rw [hR s hs,←mul_assoc]
      exact ((hV s hs).mul_const (U b)).congr_of_mem hR hs
    · have hb : 𝓝[Icc b c] s = ⊥ :=
        notMem_closure_iff_nhdsWithin_eq_bot.mp (by simpa only [isClosed_Icc.closure_eq] using hs)
      rw [hasDerivWithinAt_iff_isLittleO,hb]
      simp
  rw [←Icc_union_Icc_eq_Icc hab hbc]
  exact hLeft.union hRight

/-- Repeated short steps give a solution over the entire unit interval,
rather than an assumed global differentiable transport. -/
theorem transportFlow_exists_unit_interval {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormOneClass A] (T : ℝ → A) (hT : Continuous T)
    (K : ℝ≥0) (hK : ∀ t, ‖T t‖ ≤ K) :
    ∃ U : ℝ → A, U 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt U (T t * U t) (Icc (0:ℝ) 1) t := by
  let ε : ℝ := 1 / (2*(K:ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he (n : ℕ) : ∃ U : ℝ → A, U 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) ((n+1:ℕ)*ε),
      HasDerivWithinAt U (T t * U t) (Icc (0:ℝ) ((n+1:ℕ)*ε)) t := by
    induction n with
    | zero => simpa only [Nat.zero_add,Nat.cast_one,one_mul,zero_add,ε] using
        transportLocalFlow_exists T hT K hK 0
    | succ n ih =>
      obtain ⟨U,hU0,hU⟩ := ih
      let b : ℝ := (n+1:ℕ)*ε
      obtain ⟨V,hV0,hV⟩ := transportLocalFlow_exists T hT K hK b
      obtain ⟨F,hF0,hF⟩ := transportLocalFlow_glue T U V (a:=0) (b:=b) (c:=b+ε)
        (by dsimp [b]; positivity) (le_add_of_nonneg_right hε.le) hU hV hV0
      have hb : b+ε = ((n+1+1:ℕ):ℝ)*ε := by dsimp [b]; push_cast; ring
      rw [hb] at hF
      exact ⟨F,hF0.trans hU0,hF⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨U,hU0,hU⟩ := he n
  have hl : 1 ≤ ((n+1:ℕ):ℝ)*ε := by
    have h := (div_lt_iff₀ hε).mp hn
    push_cast
    nlinarith
  exact ⟨U,hU0,fun t ht => (hU t ⟨ht.1,ht.2.trans hl⟩).mono (Icc_subset_Icc_right hl)⟩

open scoped Matrix Matrix.Norms.L2Operator

/-- The finite-dimensional transport unitary exists on the full path
for any continuous bounded skew-Hermitian generator. -/
theorem transportFlow_matrix_unitary_exists {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (T : ℝ → Matrix n n ℂ) (hT : Continuous T)
    (K : ℝ≥0) (hK : ∀ t, ‖T t‖ ≤ K)
    (hstar : ∀ t ∈ Icc (0:ℝ) 1, (T t)ᴴ = -T t) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt U (T t * U t) (Icc (0:ℝ) 1) t ∧
        (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  obtain ⟨U,hU0,hU⟩ := transportFlow_exists_unit_interval T hT K hK
  refine ⟨U,hU0,fun t ht => ⟨hU t ht,?_⟩⟩
  have hl : (U t)ᴴ * U t = 1 :=
    transportLocalFlow_left_isometry U T ht hstar hU hU0
  exact ⟨hl,mul_eq_one_comm.mp hl⟩

end TFIMCKG
