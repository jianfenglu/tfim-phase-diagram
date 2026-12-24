module

public import TFIMCKG.NewResults.Hubs.Bridge

/-!
# Joining most retained vertices in the first round

Appendix J.3.5, L5040. Markov's inequality permits at most m/800
failed vertices, with probability at least one half. This event is
increasing in the flags and can be imposed with the low-vertex tests.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R V : Type} [Fintype R] {p x : ℝ} {m : ℕ} {T : Finset V}

theorem flagMass_few_failures (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : 0 < m)
    (ht : T.card ≤ 4*m) (hx : x ≤ 1/6400)
    {F : V → (R → Bool) → Prop} (hf : ∀ v ∈ T, 1-x ≤ flagMass p (F v)) :
    1/2 ≤ flagMass p (fun ω => (T.filter (fun v => ¬ F v ω)).card * 800 ≤ m) := by
  let μ := bernoulliProductMass (fun _ : R => p)
  let N (ω) := (T.filter (fun v => ¬ F v ω)).card
  have hn : ∀ ω, 0 ≤ μ ω := bernoulliProductMass_nonneg _ fun _ => hp
  have he (ω) : μ ω * N ω = ∑ v ∈ T, if ¬ F v ω then μ ω else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hmean : (∑ ω, μ ω * N ω) ≤ (m:ℝ)/1600 := by
    simp_rw [he]
    rw [sum_comm]
    have hb (v) (hv : v ∈ T) :
        (∑ ω, if ¬ F v ω then μ ω else 0) ≤ 1/6400 := by
      have h₀ : (∑ ω, if ¬ F v ω then μ ω else 0) = flagMass p (fun ω => ¬ F v ω) := by
        refine sum_congr rfl fun ω _ => ?_
        congr 1
      rw [h₀]
      rw [flagMass_not]
      linarith only [hf v hv,hx]
    refine (sum_le_sum hb).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ht' : (T.card:ℝ) ≤ 4*m := by exact_mod_cast ht
    linarith only [ht']
  have hbad : flagMass p (fun ω => ¬ N ω * 800 ≤ m) * m ≤ (∑ ω, μ ω * N ω)*800 := by
    rw [flagMass,orderedMeasuredEventMass,sum_mul,sum_mul]
    refine sum_le_sum fun ω _ => ?_
    split
    next hh =>
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (lt_of_not_ge hh).le) (hn ω)
    rw [zero_mul]
    have := hn ω
    positivity
  rw [flagMass_not p (fun ω => N ω * 800 ≤ m)] at hbad
  change (1:ℝ)/2 ≤ flagMass p (fun ω => N ω * 800 ≤ m)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  linarith only [hbad,hmean]

def outsideRoot (visit : V → R → Prop) (T : Finset V) (u : V) (ω : R → Bool) :=
  T.filter fun v => ¬ RodJoin visit T ω v u

omit [Fintype R] in
theorem outsideRoot.antitone (visit : V → R → Prop) (T : Finset V) (u : V) :
    Antitone (outsideRoot visit T u) := by
  intro ω η h v hv
  obtain ⟨ht,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨ht,fun hc => he (RodJoin.mono _ _ h hc)⟩

def RootReady (visit : V → R → Prop) (T L : Finset V) (u : V) (m : ℕ) (ω : R → Bool) :=
  (∀ v ∈ T ∩ L, RodJoin visit T ω v u) ∧ (outsideRoot visit T u ω).card*800 ≤ m

theorem rootReady_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : 0 < m)
    (ht : T.card ≤ 4*m) (hx₀ : 0 ≤ x) (hx : x ≤ 1/6400)
    {visit : V → R → Prop} {u : V} (L : Finset V)
    (hf : ∀ v ∈ T, 1-x ≤ flagMass p (fun ω => RodJoin visit T ω v u)) :
    (1-x)^L.card * (1/2) ≤ flagMass p (RootReady visit T L u m) := by
  have h₀ : 0 ≤ 1-x := by linarith only [hx]
  let F v ω := RodJoin visit T ω v u
  have hl : (1-x)^L.card ≤ flagMass p (fun ω => ∀ v ∈ T ∩ L, F v ω) :=
    (pow_le_pow_of_le_one h₀ (sub_le_self _ hx₀) (card_le_card inter_subset_right)).trans
      (flagMass_all_ge hp h₀ (fun v _ => RodJoin.mono v u) (fun v h => hf v (mem_inter.mp h).1))
  have hr : 1/2 ≤ flagMass p (fun ω => (outsideRoot visit T u ω).card*800 ≤ m) :=
    flagMass_few_failures (F := F) hp hm ht hx hf
  refine (mul_le_mul hl hr (by norm_num) (flagMass_nonneg hp _)).trans ?_
  refine bernoulliProductMass_assoc (fun _ => hp) ?_ ?_
  · exact fun _ _ h h₁ v hv => RodJoin.mono _ _ h (h₁ v hv)
  exact fun _ _ h h₁ =>
    (Nat.mul_le_mul_right _ (card_le_card (outsideRoot.antitone visit T u h))).trans h₁

end TFIMCKG
