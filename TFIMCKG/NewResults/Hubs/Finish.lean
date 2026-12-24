module

public import TFIMCKG.NewResults.Hubs.Most
public import TFIMCKG.NewResults.Flags.Union

/-!
# The second round connects the remaining vertices

Appendix J.3.5, L5040–5042. Every vertex left outside the root
component is non-low. At most half its guaranteed retained
neighbors can lie outside, even for the worst first-round outcome
satisfying the two requirements.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R V : Type} [Fintype R] {p q r : ℝ}

theorem flagMass_two_rounds (hp : p ∈ Set.Icc (0:ℝ) 1)
    {A B : (R → Bool) → Prop} (hr : 0 ≤ r) (ha : q ≤ flagMass p A)
    (hb : ∀ η, A η → r ≤ flagMass p (fun ω => B (η ⊔ ω))) :
    q*r ≤ flagMass (1-(1-p)^2) B := by
  let μ := bernoulliProductMass (fun _ : R => p)
  have hn : ∀ ω, 0 ≤ μ ω := bernoulliProductMass_nonneg _ fun _ => hp
  have he : flagMass (1-(1-p)^2) B = ∑ η, μ η * flagMass p (fun ω => B (η ⊔ ω)) := by
    have h := bernoulliProductMass_two_rounds p (fun z => if B z then (1:ℝ) else 0)
    unfold flagMass orderedMeasuredEventMass
    simpa only [mul_ite,mul_one,mul_zero] using h
  rw [he]
  refine (mul_le_mul_of_nonneg_right ha hr).trans ?_
  rw [flagMass,orderedMeasuredEventMass,sum_mul]
  refine sum_le_sum fun η _ => ?_
  split
  next h => exact mul_le_mul_of_nonneg_left (hb η h) (hn η)
  rw [zero_mul]
  exact mul_nonneg (hn _) (flagMass_nonneg hp _)

variable [Fintype V] {visit : V → R → Prop} {rod : V → V → R}
    {m : ℕ} {Δ : ℝ} {s : ℕ → ℝ} {E H : V → V → Prop}
    (D : ContactData m Δ s visit rod E H) {T : Finset V} {u : V}

include D in
theorem ContactData.second_round (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (he : Even T.card) {η : R → Bool} (h : RootReady visit T (lowVertices m E) u m η)
    (hn : ∀ v ∈ univ \ lowVertices m E, (m:ℝ)/400 ≤ ((crossNeighbors E v ∩ T).card:ℝ)) :
    (1 - Real.exp (-(p^3/3)*((m:ℝ)/800)/Δ))^(4*m) ≤
      flagMass p (fun ω => FlagsEven visit T (η ⊔ ω)) := by
  let U := outsideRoot visit T u η
  let G (v : V) (ω : R → Bool) := RodJoin visit T (η ⊔ ω) v u
  have hm (v : V) (_ : v ∈ U) : Monotone (G v) :=
    fun _ _ hh => RodJoin.mono _ _ (sup_le_sup le_rfl hh)
  have hv (v : V) (hv : v ∈ U) :
      1 - Real.exp (-(p^3/3)*((m:ℝ)/800)/Δ) ≤ flagMass p (G v) := by
    obtain ⟨ht,hj⟩ := mem_filter.mp hv
    have hlow : v ∉ lowVertices m E := fun hl => hj (h.1 v (mem_inter.mpr ⟨ht,hl⟩))
    let N := crossNeighbors E v ∩ T
    have hs : (m:ℝ)/400 ≤ N.card := hn v (mem_sdiff.mpr ⟨mem_univ _,hlow⟩)
    have hu : (U.card:ℝ)*800 ≤ m := by exact_mod_cast h.2
    have hb : (N.card:ℝ) ≤ ((N \ U).card:ℝ) + U.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s := N) (t := U))
    have hd : (m:ℝ)/800 ≤ (N \ U).card := by linarith only [hu,hs,hb]
    refine D.join_direct hp hΔ ht hd ?_
    intro a ha
    obtain ⟨hN,hU⟩ := mem_sdiff.mp ha
    obtain ⟨ha',hT⟩ := mem_inter.mp hN
    exact ⟨hT,(D.edge _ _ (mem_filter.mp ha').2).2,
      by_contra fun h₁ => hU (mem_filter.mpr ⟨hT,h₁⟩)⟩
  have h₀ := flag_success_nonneg hp.1 (show 0 ≤ (m:ℝ)/800 by positivity) hΔ
  refine (pow_le_pow_of_le_one h₀ (sub_le_self _ (Real.exp_pos _).le)
    ((card_le_univ U).trans D.size.2)).trans ((flagMass_all_ge hp h₀ hm hv).trans ?_)
  refine flagMass_mono hp fun ω hω => flagsEven_of_root he u ?_
  intro v hv
  by_cases hj : RodJoin visit T η v u
  · exact RodJoin.mono _ _ le_sup_left hj
  exact hω v (mem_filter.mpr ⟨hv,hj⟩)

end TFIMCKG
