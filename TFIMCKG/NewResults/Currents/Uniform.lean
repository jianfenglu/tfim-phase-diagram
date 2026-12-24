module

public import TFIMCKG.NewResults.Currents.Starts
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A success probability independent of volume and mesh

Appendix I.2.2, L4560–4568. For a small transverse hitting set force
a bounded number of full rods. For a large one the exponential decay of
failure on disjoint trials beats the quadratic charge for pairs of starts.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter
open scoped Classical

/-- A constant for the two regimes. The witnesses to failure may use
the two starts themselves. The trials may avoid any previously used
set of fewer than b rods, including the rods of the two starts. -/
def RodSuccess (g c : ℝ) : Prop :=
  ∀ {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] {M : ℕ}
    {μ : (GraphFKEdge R E M → Bool) → ℝ}, (∀ ω, 0 ≤ μ ω) → TemporalFloor μ g →
    ∀ (T : Finset R) (b : ℕ), T.card ≤ 2*b →
    ∀ (B : (GraphFKEdge R E M → Bool) → Prop)
      (D : GraphFKVertex R M → GraphFKVertex R M → (GraphFKEdge R E M → Bool) → Prop),
    (∃ S : Finset R, S.card ≤ 6*b ∧ ∀ ω, allVertical S ω → B ω) →
    (∀ x y, ∀ U : Finset R, U.card < b →
      ∃ S : Finset R, S.card ≤ 2 ∧ Disjoint S U ∧ ∀ ω, allVertical S ω → D x y ω) →
    (∀ ω, ¬ B ω → ∃ x y : GraphFKVertex R M, x.1 ∈ T ∧ y.1 ∈ T ∧ x ≠ y ∧
      segmentStart x ω ∧ segmentStart y ω ∧ ¬D x y ω) →
    c * (∑ ω, μ ω) ≤ orderedMeasuredEventMass μ B

variable {g : ℝ}

private theorem tail_price (hg : 0 ≤ g) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (10*(1+4*g))^2 * ((n:ℝ)^2 * (1 - Real.exp (-4*g)^2)^n) ≤ 1/2 := by
  have hu := Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)
  have hr := sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hu (n := 2))
  have hr' : 1 - Real.exp (-4*g)^2 < 1 := sub_lt_self 1 (by positivity)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').const_mul ((10*(1+4*g))^2)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)))
  exact ⟨max N 1, le_max_right _ _, fun n hn => hN n ((le_max_left _ _).trans hn)⟩

theorem exists_rodSuccess (hg : 0 ≤ g) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ RodSuccess g c := by
  obtain ⟨N,hN,hprice⟩ := tail_price hg
  let r := Real.exp (-4*g)
  let c := min (1/2) (r ^ (6*(2*N+2)))
  have hu : c ≤ 1/2 := min_le_left _ _
  refine ⟨c, by unfold c r; positivity, hu.trans (by norm_num), ?_⟩
  intro R E _ _ _ _ M μ hμ hf T b hb B D hsmall ht hx
  have hm : 0 ≤ ∑ ω, μ ω := Finset.sum_nonneg fun ω _ => hμ ω
  by_cases h : b < 2*N+2
  · obtain ⟨S,hS,hs⟩ := hsmall
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm).trans
      ((hf.entire hμ hg S (by omega : S.card ≤ 6*(2*N+2))).trans
        (orderedMeasuredEventMass_mono μ hμ hs))
  let n := b/2 - 1
  have hn : N ≤ n := by unfold n; omega
  have hb' : (T.card:ℝ) ≤ 10*n := by exact_mod_cast (by unfold n; omega : T.card ≤ 10*n)
  have hr : 0 ≤ 1 - r^2 := sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)))
  have hp : (T.card * (1+4*g))^2 * (1-r^2)^n ≤ 1/2 := by
    apply le_trans _ (hprice n hn)
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (T.card:ℝ) * (1 + 4*g))
        (mul_le_mul_of_nonneg_right hb' (by positivity)) 2) (pow_nonneg hr n)).trans_eq ?_
    unfold r
    ring
  have hfail := (hf.failure_le hμ hg T b n (by unfold n; omega) B D ht hx).trans
    (mul_le_mul_of_nonneg_right hp hm)
  have hsplit := orderedMeasuredEventMass_split μ (fun _ => True) B
  simp only [true_and] at hsplit
  rw [show orderedMeasuredEventMass μ (fun _ => True) = ∑ ω, μ ω by
    simp [orderedMeasuredEventMass]] at hsplit
  linarith only [hsplit, hfail, mul_le_mul_of_nonneg_right hu hm]

end TFIMCKG
