module

public import TFIMCKG.NewResults.Groups.Connect
public import TFIMCKG.NewResults.Groups.Assignment
public import TFIMCKG.NewResults.Groups.Neighbors

/-!
# Few low vertices, finite probability bound

Appendix J.3.4, L5021–5030. First suppress all low vertices, then
enforce the class conditions and the common-neighbor lower bounds
under fair thinning on the remaining vertices. Center contacts
require one round of independent flags.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

def overlapFraction : ℝ := (1/200:ℝ)^2/8

def centerProbability : ℝ := Real.exp (-(32/(1/200:ℝ)^2)*Real.log 4)

theorem overlapFraction_pos : 0 < overlapFraction := by
  unfold overlapFraction
  positivity

theorem centerProbability_pos : 0 < centerProbability := Real.exp_pos _

theorem centerProbability_le {n : ℕ} (hn : (n:ℝ) ≤ 32/(1/200:ℝ)^2) :
    centerProbability ≤ (1/4:ℝ)^n := by
  rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_nat_mul,← Real.exp_neg]
  unfold centerProbability
  rw [Real.exp_le_exp,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num)))

variable {V R : Type} [Fintype V] [Fintype R] {p Δ : ℝ} {m : ℕ} {s : ℕ → ℝ}
    {visit : V → R → Prop} {rod : V → V → R} {E H : V → V → Prop}
    (D : ContactData m Δ s visit rod E H)

include D in
theorem ContactData.assigned_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    {W S : Finset V} (hS : S ⊆ W) (hcard : (S.card:ℝ) ≤ 32/(1/200:ℝ)^2)
    {f : V → V} (hfix : ∀ u ∈ S, f u = u) (ha : ∀ v ∈ W, f v ∈ S)
    {N : V → Finset V} (hN : ∀ v ∈ W \ S, N v ⊆ W)
    (hne : ∀ v ∈ W \ S, ∀ a ∈ N v, E v a ∧ E (f v) a)
    {d : ℝ} (hd₀ : 0 ≤ d/4) (hd : ∀ v ∈ W \ S, d ≤ ((N v).card:ℝ)) :
    (centerProbability - 4*m*Real.exp (-(1/20)*d)) *
        (1 - Real.exp (-(p^3/3)*(d/4)/Δ))^(4*m) ≤
      fairSubsets (fun T => flagMass p (FlagsEven visit T)) W := by
  have hsize : (((W \ S).card):ℝ) ≤ 4*m := by
    exact_mod_cast (card_le_univ (W \ S)).trans D.size.2
  have hQ := fairSubsets_good_ge (W := W) (S := W \ S) (N := N) (d := d)
    (ExactClassParity W S f) hN hd
  have hP := (sub_le_sub ((centerProbability_le hcard).trans (fairSubsets_exactClassParity_ge hS hfix))
      (mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-(1/20)*d)).le)).trans hQ
  refine (mul_le_mul_of_nonneg_right hP (pow_nonneg (flag_success_nonneg hp.1 hd₀ hΔ) _)).trans ?_
  convert fairSubsets_ge_of_event (G := fun T => flagMass p (FlagsEven visit T)) (W := W)
    (P := fun T => ExactClassParity W S f T ∧ ∀ v ∈ W \ S, d/4 ≤ ((N v ∩ T).card:ℝ))
    (fun T _ => flagMass_nonneg hp _) (fun T ht h => D.join_classes hp hΔ hd₀ hfix ha ht
      (h.1.classParity hS hfix ht) hne h.2) using 1
  congr 2
  funext T
  congr 1

include D in
theorem ContactData.few_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (hm : 0 < m) (hlow : (lowVertices m E).card * 200 ≤ m) :
    let d := overlapFraction*m
    (1/2:ℝ)^(lowVertices m E).card *
      ((centerProbability - 4*m*Real.exp (-(1/20)*d)) *
        (1 - Real.exp (-(p^3/3)*(d/4)/Δ))^(4*m)) ≤ fairFlagSuccess visit p := by
  intro d
  let W := univ \ lowVertices m E
  let A v := crossNeighbors E v \ lowVertices m E
  obtain ⟨S,hS,hcard,f,hfix,ha,hcommon⟩ := exists_cross_center_assignment hm D.size.2 hlow
  let N v := A v ∩ A (f v)
  have hN (v) (_ : v ∈ W \ S) : N v ⊆ W :=
    inter_subset_left.trans (sdiff_subset_sdiff_left _ (subset_univ _))
  have hd (v) (hv : v ∈ W \ S) : d ≤ ((N v).card:ℝ) := hcommon v hv
  have hd₀ : 0 ≤ d/4 := div_nonneg
    (mul_nonneg overlapFraction_pos.le (Nat.cast_nonneg _)) (by norm_num)
  have hW : univ \ W = lowVertices m E := by
    ext v
    simp [W]
  refine le_trans ?_ (fairFlagSuccess_restrict visit hp W)
  rw [hW]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine D.assigned_lower hp hΔ hS hcard hfix ha hN ?_ hd₀ hd
  intro v _ a hmem
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hmem
  exact ⟨(mem_filter.mp (mem_sdiff.mp h₁).1).2,(mem_filter.mp (mem_sdiff.mp h₂).1).2⟩

end TFIMCKG
