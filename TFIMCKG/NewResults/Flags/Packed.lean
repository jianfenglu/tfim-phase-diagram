module

public import TFIMCKG.NewResults.Flags.Trials
public import TFIMCKG.NewResults.Groups.Pack

/-!
# From visitor loads to successful promotion

Appendix J.3.3–5, L5017–5042. A trial can use up to three distinct
rods, allowing the two contacts with an intermediate pair as well
as the internal contact of the pair. One round suffices for that path.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R I V : Type} [Fintype R] [Fintype V] {p Δ : ℝ}

abbrev flagMass (p : ℝ) (F : (R → Bool) → Prop) :=
  orderedMeasuredEventMass (bernoulliProductMass (fun _ => p)) F

theorem flagMass_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (F : (R → Bool) → Prop) :
    0 ≤ flagMass p F :=
  orderedMeasuredEventMass_nonneg _ (bernoulliProductMass_nonneg _ fun _ => hp) F

theorem flagMass_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {F G : (R → Bool) → Prop}
    (h : ∀ ω, F ω → G ω) : flagMass p F ≤ flagMass p G :=
  orderedMeasuredEventMass_mono _ (bernoulliProductMass_nonneg _ fun _ => hp) h

theorem flagMass_not (p : ℝ) (F : (R → Bool) → Prop) :
    flagMass p (fun ω => ¬ F ω) = 1 - flagMass p F := by
  have he := orderedMeasuredEventMass_split (bernoulliProductMass fun _ => p) (fun _ => True) F
  simp only [true_and] at he
  rw [eq_sub_iff_add_eq,add_comm,← he]
  simp [orderedMeasuredEventMass,bernoulliProduct_totalMass]

theorem flagMass_ge_of_disjoint (hp : p ∈ Set.Icc (0:ℝ) 1)
    {s : Finset I} {A : I → Finset R} (hs : ∀ i ∈ s, (A i).card ≤ 3)
    (hd : (s : Set I).PairwiseDisjoint A) {F : (R → Bool) → Prop}
    (hf : ∀ i ∈ s, ∀ ω, orderedFKAllValue (A i) true ω → F ω) :
    1 - Real.exp (-(p^3)*s.card) ≤ flagMass p F := by
  have h₁ : flagMass p (fun ω => ¬ F ω) ≤ flagMass p (noFlagTrial s A) :=
    flagMass_mono hp (fun ω h i hi ha => h (hf i hi ω ha))
  have h₂ : (1-p^3)^s.card ≤ Real.exp (-(p^3)*s.card) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2))
      (by linarith only [Real.add_one_le_exp (-(p^3))]) _
  rw [flagMass_not] at h₁
  exact sub_le_comm.mp (h₁.trans ((noFlagTrial_mass hp hs hd).trans h₂))

omit [Fintype V] in
theorem flagMass_ge_of_load (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    {s : Finset I} {A : I → Finset R}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hs : ∀ i ∈ s, (A i).card ≤ 3)
    (hl : ∀ r ∈ s.biUnion A, ((s.filter fun i => r ∈ A i).card : ℝ) ≤ Δ)
    {F : (R → Bool) → Prop} (hf : ∀ i ∈ s, ∀ ω, orderedFKAllValue (A i) true ω → F ω) :
    1 - Real.exp (-(p^3/3)*s.card/Δ) ≤ flagMass p F := by
  obtain ⟨t,ht,hd,hc⟩ := exists_disjoint_rod_trials hne hs hl
  refine le_trans ?_ (flagMass_ge_of_disjoint hp (fun i hi => hs i (ht hi)) hd
    (fun i hi => hf i (ht hi)))
  refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) _
  rw [le_div_iff₀ hΔ]
  push_cast at hc
  have h₀ := hp.1
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ p^3)]

theorem flagMass_ge_of_groups (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    {s : Finset I} {A : I → Finset R} {B : I → Finset V} {visit : V → R → Prop}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hs : ∀ i ∈ s, (A i).card ≤ 3)
    (hd : (s : Set I).PairwiseDisjoint B)
    (hinc : ∀ i ∈ s, ∀ r ∈ A i, ∃ v ∈ B i, visit v r)
    (hl : ∀ r ∈ s.biUnion A, ((univ.filter fun v => visit v r).card : ℝ) ≤ Δ)
    {F : (R → Bool) → Prop} (hf : ∀ i ∈ s, ∀ ω, orderedFKAllValue (A i) true ω → F ω) :
    1 - Real.exp (-(p^3/3)*s.card/Δ) ≤ flagMass p F := by
  refine flagMass_ge_of_load hp hΔ hne hs (fun r hr => ?_) hf
  exact (Nat.cast_le.mpr (card_rod_trials_le_of_disjoint_groups hd hinc r)).trans (hl r hr)

end TFIMCKG
