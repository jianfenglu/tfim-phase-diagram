module

public import TFIMCKG.NewResults.Groups.Parity
public import TFIMCKG.NewResults.Flags.Steps

/-!
# Connecting the center classes after thinning

Appendix J.3.4, L5026–5030. All retained vertices in a class must
agree with its center in every test. The classes can merge freely
since every class has even size.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R V : Type} {visit : V → R → Prop} {T S W : Finset V} {f : V → V}
    {ω : R → Bool} {p q : ℝ}

theorem ClassParity.flagsEven (h : ClassParity S f T) (ha : ∀ v ∈ T, f v ∈ S)
    (hj : ∀ v ∈ T, RodJoin visit T ω v (f v)) : FlagsEven visit T ω := by
  intro c hc
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_eq_zero fun u hu => sum_binaryBit_of_constant (h u hu).1 (c u) ?_
  intro v hv
  obtain ⟨ht,he⟩ := mem_filter.mp hv
  exact (hj v ht c hc).trans (congrArg c he)

theorem fairSubsets_ge_of_event {P : Finset V → Prop} [DecidablePred P] {G : Finset V → ℝ}
    (hg : ∀ T ⊆ W, 0 ≤ G T) (h : ∀ T ⊆ W, P T → q ≤ G T) :
    fairSubsets (fun T => if P T then 1 else 0) W * q ≤ fairSubsets G W := by
  unfold fairSubsets
  rw [div_mul_eq_mul_div,sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun T ht => ?_) (by positivity)
  by_cases hp : P T
  · simpa only [ite_eq_left hp,one_mul] using h T (mem_powerset.mp ht) hp
  simpa only [ite_eq_right hp,zero_mul] using hg T (mem_powerset.mp ht)

variable [Fintype V] [Fintype R]

def fairFlagSuccess (visit : V → R → Prop) (p : ℝ) :=
  fairSubsets (fun T => flagMass p (FlagsEven visit T)) univ

theorem fairFlagSuccess_restrict (visit : V → R → Prop) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (W : Finset V) :
    (1/2:ℝ)^(univ \ W).card * fairSubsets (fun T => flagMass p (FlagsEven visit T)) W ≤
      fairFlagSuccess visit p := by
  rw [← fairSubsets_subset_univ]
  unfold fairFlagSuccess fairSubsets
  refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
  split
  · exact le_rfl
  exact flagMass_nonneg hp _

variable {rod : V → V → R} {E H : V → V → Prop} {Δ d : ℝ}
    {m : ℕ} {s : ℕ → ℝ} (D : ContactData m Δ s visit rod E H)

include D in
theorem ContactData.join_classes (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hfix : ∀ u ∈ S, f u = u)
    (ha : ∀ v ∈ W, f v ∈ S) (ht : T ⊆ W) (hc : ClassParity S f T)
    {N : V → Finset V}
    (hn : ∀ v ∈ W \ S, ∀ a ∈ N v, E v a ∧ E (f v) a)
    (hsize : ∀ v ∈ W \ S, d ≤ ((N v ∩ T).card:ℝ)) :
    (1-Real.exp (-(p^3/3)*d/Δ))^(4*m) ≤ flagMass p (FlagsEven visit T) := by
  have hn₀ := flag_success_nonneg hp.1 hd hΔ
  have he : 1-Real.exp (-(p^3/3)*d/Δ) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  let F v ω := RodJoin visit T ω v (f v)
  have hv (v) (ht' : v ∈ T) : 1-Real.exp (-(p^3/3)*d/Δ) ≤ flagMass p (F v) := by
    by_cases h : v ∈ S
    · refine he.trans_eq ?_
      have hF (ω) : F v ω := by unfold F; rw [hfix v h];exact RodJoin.refl _
      simp [flagMass,orderedMeasuredEventMass,hF,bernoulliProduct_totalMass]
    have hw := mem_sdiff.mpr ⟨ht ht',h⟩
    refine D.join_two_step hp hΔ ht' (hc.mem_center ha ht ht') (hsize v hw) ?_
    intro a h₁
    obtain ⟨hN,hT⟩ := mem_inter.mp h₁
    obtain ⟨h₁,h₂⟩ := hn v hw a hN
    obtain ⟨r,hr,hs⟩ := (D.edge _ _ h₂).2
    exact ⟨hT,(D.edge _ _ h₁).2,r,hs,hr⟩
  refine (pow_le_pow_of_le_one hn₀ he ((card_le_univ T).trans D.size.2)).trans ?_
  refine (flagMass_all_ge hp hn₀ (fun v _ => RodJoin.mono v (f v)) hv).trans ?_
  exact flagMass_mono hp fun _ h => hc.flagsEven (fun v ht' => ha v (ht ht')) h

end TFIMCKG
