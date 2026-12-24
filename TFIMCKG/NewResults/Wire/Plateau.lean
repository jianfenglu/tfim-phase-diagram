module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A uniform finite choice of separated scales

Appendix J.9.3, p. 140, L5387–5396. An array increasing in its first
index and decreasing in its second admits two separated windows with
both values close from above to one common comparison value. Compactness
of the space of bounded arrays makes the scale bound uniform.
-/

public section
namespace TFIMCKG.Wire
open Filter
open scoped Topology

variable {ε : ℝ}

/-- For a single array, approximate the supremum of its row infima
and then the infima of the two selected rows. Strict inequalities let
the same four indices work for all sufficiently close arrays. -/
private theorem strict_plateau (hε : 0 < ε) (r : ℕ) (f : ℕ → ℕ) (p : ℕ → ℕ → ℝ)
    (h₀ : ∀ i j, 0 ≤ p i j) (h₁ : ∀ i j, p i j ≤ 1)
    (hm : ∀ j, Monotone fun i => p i j) (ha : ∀ i, Antitone (p i)) :
    ∃ a b c d : ℕ, r ≤ a ∧ f a ≤ b ∧ f b ≤ c ∧ f c ≤ d ∧
      p a b < p a (f d) + ε ∧ p c d < p a (f d) + ε := by
  let q (i) := ⨅ j, p i j
  have hlo (i) : BddBelow (Set.range (p i)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact h₀ i j
  have hq (i j) : q i ≤ p i j := ciInf_le (hlo i) j
  have hup : BddAbove (Set.range q) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hq i 0).trans (h₁ i 0)
  have hhalf := half_pos hε
  have row (i k : ℕ) : ∃ j, k ≤ j ∧ p i j < q i + ε/2 := by
    obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt (f := p i) (lt_add_of_pos_right (q i) hhalf)
    exact ⟨max k t,le_max_left _ _,(ha i (le_max_right _ _)).trans_lt ht⟩
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup (f := q) (sub_lt_self (⨆ j, q j) hhalf)
  let a := max r i
  obtain ⟨b,hb,hb'⟩ := row a (f a)
  let c := f b
  obtain ⟨d,hd,hd'⟩ := row c (f c)
  refine ⟨a,b,c,d,le_max_left _ _,hb,le_rfl,hd,?_,?_⟩
  · linarith only [hb',hq a (f d),hε]
  have hi' : q i ≤ p a (f d) := (hq i _).trans (hm _ (le_max_right r i))
  linarith only [hi,hi',hd',le_ciSup hup c]

/-- The bound is chosen before the array. The required spacing function
can be arbitrary, with no growth or monotonicity hypothesis. -/
theorem finite_plateau (hε : 0 < ε) (r : ℕ) (f : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ p i j) → (∀ i j, p i j ≤ 1) →
      (∀ j, Monotone fun i => p i j) → (∀ i, Antitone (p i)) →
      ∃ a b c d : ℕ, r ≤ a ∧ f a ≤ b ∧ f b ≤ c ∧ f c ≤ d ∧ d ≤ N ∧
        p a b ≤ p a (f d) + ε ∧ p c d ≤ p a (f d) + ε := by
  by_contra h
  simp only [not_exists,not_forall] at h
  choose P h₀ h₁ hm ha hbad using h
  have hcompact : IsCompact {p : ℕ → ℕ → ℝ | ∀ i j, p i j ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => {x : ℕ → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1})
      fun _ => isCompact_pi_infinite (s := fun _ : ℕ => Set.Icc (0 : ℝ) 1) fun _ => isCompact_Icc
  obtain ⟨p,hp,φ,hφ,ht⟩ := hcompact.tendsto_subseq (x := P)
    (fun k i j => ⟨h₀ k i j,h₁ k i j⟩)
  have cv (i j) : Tendsto (fun k => P (φ k) i j) atTop (𝓝 (p i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j
  have hmp (j) : Monotone fun i => p i j := fun i i' hii' =>
    le_of_tendsto_of_tendsto' (cv i j) (cv i' j) (fun k => hm (φ k) j hii')
  have hap (i) : Antitone (p i) := fun j j' hjj' =>
    le_of_tendsto_of_tendsto' (cv i j') (cv i j) (fun k => ha (φ k) i hjj')
  obtain ⟨a,b,c,d,hr,hb,hc,hd,hab,hcd⟩ :=
    strict_plateau hε r f p (fun i j => (hp i j).1) (fun i j => (hp i j).2) hmp hap
  have ht' := (cv a (f d)).add_const ε
  obtain ⟨k,hk,h₁',h₂'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop d)).and
    (((cv a b).eventually_lt ht' hab).and ((cv c d).eventually_lt ht' hcd))).exists
  exact hbad (φ k) a b c d ⟨hr,hb,hc,hd,hk,h₁'.le,h₂'.le⟩

end TFIMCKG.Wire
