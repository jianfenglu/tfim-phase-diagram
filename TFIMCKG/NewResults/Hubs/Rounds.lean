module

public import TFIMCKG.NewResults.Hubs.Finish
public import TFIMCKG.NewResults.Groups.Hubs
public import TFIMCKG.NewResults.Groups.Connect
public import TFIMCKG.NewResults.Groups.Neighbors

/-!
# Two rounds for the many-hub alternative

Appendix J.3.5, L5034–5042. Retain many entire pairs and impose
even total parity. In the first round an internal link of a pair is
promoted in the same trial as its two external contacts. Every
remaining vertex is attached in a fresh independent round.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V R : Type} [Fintype V] [Fintype R] {visit : V → R → Prop}
    {rod : V → V → R} {m : ℕ} {Δ p r x : ℝ} {s : ℕ → ℝ} {E H : V → V → Prop}
    (D : ContactData m Δ s visit rod E H) {T : Finset V} {M : Finset (V × V)}

include D

theorem ContactData.hub_rounds (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (hm : 0 < m) (hh : ∀ e ∈ M, H e.1 e.2)
    (hd : (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)))
    (hr : 0 < r) (hn : r ≤ ((retainedPairs M T).card:ℝ)) (he : Even T.card)
    (hg : ∀ v ∈ univ \ lowVertices m E, (m:ℝ)/400 ≤ ((crossNeighbors E v ∩ T).card:ℝ))
    (hx : Real.exp (-(p^3/3)*r/Δ) ≤ 1/6400) :
    (1 - Real.exp (-(p^3/3)*r/Δ))^(lowVertices m E).card * (1/2) *
        (1 - Real.exp (-(p^3/3)*((m:ℝ)/800)/Δ))^(4*m) ≤
      flagMass (1-(1-p)^2) (FlagsEven visit T) := by
  have ht : 0 < (retainedPairs M T).card := by exact_mod_cast hr.trans_le hn
  obtain ⟨e,h⟩ := card_pos.mp ht
  have hu := (mem_retainedPairs.mp h).2.1
  have hv (v) (hv : v ∈ T) := D.join_via_hubs hp hΔ hh hd hn hv hu
  refine flagMass_two_rounds hp (pow_nonneg (flag_success_nonneg hp.1 (by positivity) hΔ) _)
    (rootReady_lower hp hm ((card_le_univ T).trans D.size.2) (Real.exp_pos _).le hx
      (lowVertices m E) hv) ?_
  exact fun _ ha => D.second_round hp hΔ he ha hg

theorem ContactData.hubs_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (hm : 3 ≤ m) (hh : ∀ e ∈ M, H e.1 e.2)
    (hd : (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)))
    (hr : 0 < r) (hn : r ≤ (M.card:ℝ)/8)
    (hx : Real.exp (-(p^3/3)*r/Δ) ≤ 1/6400) :
    (1/16 - 4*m*Real.exp (-(1/20)*((m:ℝ)/100))) *
      ((1 - Real.exp (-(p^3/3)*r/Δ))^(lowVertices m E).card * (1/2) *
        (1 - Real.exp (-(p^3/3)*((m:ℝ)/800)/Δ))^(4*m)) ≤
      fairFlagSuccess visit (1-(1-p)^2) := by
  let W := univ \ lowVertices m E
  let P (T : Finset V) := Even T.card ∧ (M.card:ℝ)/8 ≤ ((retainedPairs M T).card:ℝ)
  have hne (e) (h : e ∈ M) := (D.edge _ _ (D.hub _ _ (hh e h)).1).1
  have hP : 1/16 ≤ fairSubsets (fun T => @ite ℝ (P T) (Classical.propDecidable _) 1 0) univ := by
    convert fairSubsets_even_retainedPairs_ge (hm.trans D.size.1) hne using 1
    congr 1
    funext T
    unfold P
    congr 1
  have hs (v) (hv : v ∈ W) : (m:ℝ)/100 ≤ (crossNeighbors E v).card := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (not_lt.mp fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hu := fairSubsets_good_ge P (W := univ) (S := W) (N := crossNeighbors E)
    (fun _ _ => subset_univ _) hs
  have hsize : (W.card:ℝ) ≤ 4*m := by exact_mod_cast (card_le_univ W).trans D.size.2
  have h₁ := (sub_le_sub hP
    (mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-(1/20)*((m:ℝ)/100))).le)).trans hu
  have h₂ := flag_success_nonneg hp.1 hr.le hΔ
  have h₃ := flag_success_nonneg hp.1 (show 0 ≤ (m:ℝ)/800 by positivity) hΔ
  have h₄ : 1-(1-p)^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1)),
      sub_le_self _ (sq_nonneg _)⟩
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  unfold fairFlagSuccess
  have hf (T : Finset V) (_ : T ⊆ univ)
      (h : P T ∧ ∀ i ∈ W, (m:ℝ)/100/4 ≤ ((crossNeighbors E i ∩ T).card:ℝ)) :=
    D.hub_rounds hp hΔ (by omega) hh hd hr (hn.trans h.1.2) h.1.1
      (by simpa only [show (m:ℝ)/100/4 = m/400 by ring] using h.2) hx
  convert fairSubsets_ge_of_event (fun T _ => flagMass_nonneg h₄ (FlagsEven visit T)) hf using 1
  congr 2
  funext T
  congr 1

end TFIMCKG
