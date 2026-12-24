module

public import TFIMCKG.NewResults.Load.Tuple
public import TFIMCKG.NewResults.Load.Small
public import TFIMCKG.NewResults.Load.Factorial
public import TFIMCKG.NewResults.Skeleton.Scale

/-!
# The load bound for a fixed shift

Appendix J.2.4, L4908–4914. The bound is uniform in the choice of
a bounded set of tests for each pair of named subfamilies. The tests
can use any fixed shift. No assumption is made about independence of
the failures at different tests.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {w h M : ℕ} {K g : ℝ}

abbrev SkeletonPair (w h M : ℕ) :=
  Finset (CylinderShape w h M) × Finset (CylinderShape w h M)

def rodOverload (Δ : ℝ) (z : CylinderVertex w h × CylinderVertex w h)
    (t : SkeletonPair w h M) : Prop :=
  Δ < (rodVisitors z.1 t.1 + rodVisitors z.2 t.2 : ℕ)

theorem transverseSkeleton_selected_tail (hK : 0 ≤ K) (hg : 0 < g)
    (choose : SkeletonPair w h M → Finset (CylinderVertex w h × CylinderVertex w h))
    {N : ℕ} (hc : ∀ u, (choose u).card ≤ N)
    {r : ℕ} {Δ : ℝ} (hΔ : 4 + (r:ℝ) ≤ Δ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    orderedMeasuredEventMass (iidMass μ) (tupleException choose (rodOverload Δ)) ≤
      ((5 * (1 + ∑ T, μ T * T.card^4))^2 * N) * ((16*K)^r / (r.factorial : ℝ)) := by
  intro μ
  obtain ⟨h₀,h₁,-,-⟩ := transverseSkeleton_probability hK hg M w h
  exact tupleException_le h₀ h₁ choose _ hc (by positivity) (fun F G h y =>
    transverseSkeleton_tuple_load hK hg F G y.1 y.2 h hΔ)

private theorem selection_factor_le {A : ℝ} (hA : 0 < A) (N : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.exp (A*k)) :
    (5 * (1+x))^2 * N ≤ Real.exp ((100*N + 2*A)*k) := by
  have h₁ : 1 ≤ Real.exp (A*k) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 100 * (N:ℝ) ≤ Real.exp (100*N*k) := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (le_mul_of_one_le_right (by positivity) hk').trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hm := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Real.exp (A*k)))
  calc
    _ ≤ (5 * (Real.exp (A*k) + Real.exp (A*k)))^2 * N := by gcongr
    _ = 100 * (N:ℝ) * (Real.exp (A*k))^2 := by ring
    _ ≤ _ := by
      rw [add_mul,Real.exp_add,mul_assoc (2:ℝ),two_mul,Real.exp_add]
      simpa only [sq] using hm

theorem critical_tuple_load_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    let K := tfimThermalCriticalCoupling g
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 5 ≤ h → ∀ᶠ M : ℕ in atTop,
      let w := h*k
      letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
      let μ := transverseSkeleton K g M w h
      ∀ choose : SkeletonPair w h M → Finset (CylinderVertex w h × CylinderVertex w h),
        (∀ u, (choose u).card ≤ N) →
        orderedMeasuredEventMass (iidMass μ)
          (tupleException choose (rodOverload (C*k / Real.log k))) ≤ Real.exp (-c*k) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  obtain ⟨A,hA,ht⟩ := critical_skeleton_moment_of_inputs hBG g hg 4 (by norm_num)
  obtain ⟨C,hC,hf⟩ := exists_factorial_threshold (by positivity : 0 < 16*K)
    (by positivity : 0 < 100*(N:ℝ) + 2*A) hc
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hf,eventually_ge_atTop 1] with k ht' hf' hk h hh
  obtain ⟨r,-,hΔ,hr⟩ := hf'
  filter_upwards [ht' h hh] with M hm w μ choose hN
  refine (transverseSkeleton_selected_tail hK.le hg choose hN hΔ).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (selection_factor_le hA N hk ?_ ?_)
    (by positivity)) hr
  · have h₀ := (transverseSkeleton_probability hK.le hg M w h).1
    exact Finset.sum_nonneg fun T _ => mul_nonneg (h₀ T) (by positivity)
  · have hrp (x : ℝ) : Real.rpow x 4 = x^4 := by
      change x ^ (4:ℝ) = x^4
      rw [Real.rpow_ofNat]
    simpa only [hrp] using hm

end TFIMCKG
