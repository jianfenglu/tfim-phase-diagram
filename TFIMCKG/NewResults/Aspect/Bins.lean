module

public import TFIMCKG.OrderedFiniteContourCost
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log

/-!
# A common dyadic bin for two independent sizes

Appendix J.2.2, p. 120, L4894–4897. Sort the part of the law in the
window by the integer base-two logarithm of its size. A positive-mass
fiber supplies both an admissible left endpoint and a lower bound on
the probability of its bin.
-/

public section
namespace TFIMCKG
open Filter Finset

private theorem orderedMeasuredEventMass_eq_filter {X : Type} [Fintype X]
    (μ : X → ℝ) (P : X → Prop) [DecidablePred P] :
    orderedMeasuredEventMass μ P = ∑ x ∈ univ.filter P, μ x := by
  rw [orderedMeasuredEventMass, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

/-- A window below `2^N` of mass at least `N*p` meets a dyadic bin
of mass at least `p`. -/
theorem exists_dyadic_bin_of_mass {X : Type} [Fintype X] {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (m : X → ℕ) {s t p : ℝ} {N : ℕ} (hs : 0 < s)
    (hN : 0 < N) (ht : t < (2:ℝ)^N) (hp : 0 < p)
    (hw : N*p ≤ orderedMeasuredEventMass μ (fun x => s ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ t)) :
    ∃ j : ℕ, j < N ∧ s/2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ t ∧
      p ≤ orderedMeasuredEventMass μ (fun x => 2^j ≤ m x ∧ m x ≤ 2*2^j) := by
  classical
  let S := univ.filter (fun x => s ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ t)
  let f (x) := Nat.log 2 (m x)
  have hS {x} (hx : x ∈ S) : s ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ t := (mem_filter.mp hx).2
  have hm {x} (hx : x ∈ S) : m x ≠ 0 := by
    exact_mod_cast (hs.trans_le (hS hx).1).ne'
  have hf : ∀ x ∈ S, f x ∈ range N := by
    intro x hx
    refine mem_range.mpr (Nat.log_lt_of_lt_pow (hm hx) ?_)
    exact_mod_cast (hS hx).2.trans_lt ht
  have hmass : (range N).card • p ≤ ∑ x ∈ S, μ x := by
    rw [card_range, nsmul_eq_mul]
    rw [orderedMeasuredEventMass_eq_filter] at hw
    exact hw
  obtain ⟨j,hj,hp'⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf
    (nonempty_range_iff.mpr hN.ne') hmass
  have hbin {x} (hx : x ∈ S.filter (fun x => f x = j)) :
      2^j ≤ m x ∧ m x ≤ 2*2^j := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m x)
    rw [pow_succ'] at hu
    exact ⟨Nat.pow_log_le_self 2 (hm hx),hu.le⟩
  obtain ⟨x,hx⟩ := nonempty_of_sum_ne_zero (hp.trans_le hp').ne'
  obtain ⟨hl,hu⟩ := hS (mem_filter.mp hx).1
  have hl' : (2:ℝ)^j ≤ m x := by exact_mod_cast (hbin hx).1
  have hu' : (m x : ℝ) ≤ 2*(2:ℝ)^j := by exact_mod_cast (hbin hx).2
  refine ⟨j,mem_range.mp hj,by linarith only [hl,hu'],hl'.trans hu,hp'.trans ?_⟩
  rw [orderedMeasuredEventMass_eq_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hμ x)
  exact mem_filter.mpr ⟨mem_univ _,hbin hx⟩

/-- One deterministic bin in the aspect window works for two independent
copies. The joint probability is the square of the single-copy mass. -/
theorem exists_aspect_bin {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type} [Fintype X] (μ : X → ℝ) (m : X → ℕ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
        1 - Real.exp (-a*k) ≤ orderedMeasuredEventMass μ
          (fun x => a*k ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ Real.exp (B*k)) →
        ∃ b : ℕ, a*k/2 ≤ (b:ℝ) ∧ (b:ℝ) ≤ Real.exp (B*k) ∧
          c/(k:ℝ)^2 ≤ (orderedMeasuredEventMass μ (fun x => b ≤ m x ∧ m x ≤ 2*b))^2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp B) (by norm_num : (1:ℝ) < 2)
  have hn₀ : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hn
    exact (Real.one_lt_exp_iff.mpr hB).asymm hn
  let d := 1/(2*(n:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  refine ⟨d^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hlim.eventually (eventually_ge_atTop 1)] with k hk hka
  intro X _ μ m hμ _ hw
  have hb : Real.exp (B*k) < (2:ℝ)^(n*k) := by
    rw [mul_comm B, Real.exp_nat_mul, pow_mul]
    exact pow_lt_pow_left₀ hn (Real.exp_pos _).le (by omega)
  have hhalf : (1:ℝ)/2 ≤ 1 - Real.exp (-a*k) := by
    have h2 : 2 ≤ Real.exp (a*k) := by linarith only [hka,Real.add_one_le_exp (a*k)]
    have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2
    rw [neg_mul, Real.exp_neg, ← one_div]
    linarith only [he]
  have heq : ((n*k:ℕ):ℝ) * (d/k) = 1/2 := by
    rw [Nat.cast_mul]
    unfold d
    field_simp
  obtain ⟨j,_,hl,hu,hp⟩ := exists_dyadic_bin_of_mass hμ m
    (show 0 < a*k by positivity) (by positivity : 0 < n*k) hb (by positivity : 0 < d/k)
    (heq.trans_le (hhalf.trans hw))
  refine ⟨2^j,?_,?_,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hl
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu
  · rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hp 2

end TFIMCKG
