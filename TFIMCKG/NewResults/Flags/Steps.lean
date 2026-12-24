module

public import TFIMCKG.NewResults.Flags.Join

/-!
# Joining through retained neighbors

Appendix J.3.4–5, L5028–5042. Each intermediate vertex contributes
one pair of chosen rods. The pair may consist of just one rod.
The same estimate covers direct attachment to an existing component.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V R I : Type} [Fintype R] {p Δ : ℝ}

theorem flagMass_all_ge (hp : p ∈ Set.Icc (0:ℝ) 1)
    {s : Finset I} {A : I → (R → Bool) → Prop} {q : ℝ} (hq : 0 ≤ q)
    (ha : ∀ i ∈ s, Monotone (A i)) (h : ∀ i ∈ s, q ≤ flagMass p (A i)) :
    q^s.card ≤ flagMass p (fun ω => ∀ i ∈ s, A i ω) := by
  refine le_trans ?_ (bernoulliProductMass_all (fun _ => hp) ha)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => hq) h

theorem flag_success_nonneg {d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hΔ : 0 < Δ) :
    0 ≤ 1 - Real.exp (-(p^3/3)*d/Δ) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd) hΔ.le))

theorem flag_success_mono {d e : ℝ} (hp : 0 ≤ p) (hΔ : 0 < Δ) (h : d ≤ e) :
    1 - Real.exp (-(p^3/3)*d/Δ) ≤ 1 - Real.exp (-(p^3/3)*e/Δ) :=
  sub_le_sub_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity))) hΔ.le)) _

variable [Fintype V] {visit : V → R → Prop} {rod : V → V → R} {E H : V → V → Prop}
  {m : ℕ} {s : ℕ → ℝ} (D : ContactData m Δ s visit rod E H) {T N : Finset V}
  {v u : V} {d : ℝ}

include D

theorem ContactData.join_two_step (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    (hv : v ∈ T) (hu : u ∈ T) (hd : d ≤ (N.card:ℝ))
    (hn : ∀ a ∈ N, a ∈ T ∧ shareRod visit v a ∧ shareRod visit a u) :
    1 - Real.exp (-(p^3/3)*d/Δ) ≤ flagMass p (fun ω => RodJoin visit T ω v u) := by
  let A (a : V) : Finset R := {rod v a,rod a u}
  refine (flag_success_mono hp.1 hΔ hd).trans (flagMass_ge_of_groups
    (s := N) (A := A) (B := fun a => {a}) (visit := visit)
    hp hΔ (fun _ _ => insert_nonempty _ _) (fun _ _ => (card_insert_le _ _).trans (by simp))
    (fun _ _ _ _ h => disjoint_singleton.mpr h) ?_ ?_ ?_)
  · intro a ha r hr
    obtain ⟨-,h₁,h₂⟩ := hn a ha
    refine ⟨a,mem_singleton_self _,?_⟩
    rcases mem_insert.mp hr with h | h
    · rw [h];exact (D.chosen _ _ h₁).2
    rw [mem_singleton.mp h];exact (D.chosen _ _ h₂).1
  · intro r hr
    obtain ⟨a,_,hr⟩ := mem_biUnion.mp hr
    rcases mem_insert.mp hr with h | h
    · rw [h];exact D.load _ _
    rw [mem_singleton.mp h];exact D.load _ _
  · intro a ha ω h
    obtain ⟨ht,h₁,h₂⟩ := hn a ha
    exact (D.join hv ht h₁ (h _ (mem_insert_self _ _))).trans
      (D.join ht hu h₂ (h _ (by simp [A])))

theorem ContactData.join_direct (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    {η : R → Bool} (hv : v ∈ T) (hd : d ≤ (N.card:ℝ))
    (hn : ∀ a ∈ N, a ∈ T ∧ shareRod visit v a ∧ RodJoin visit T η a u) :
    1 - Real.exp (-(p^3/3)*d/Δ) ≤ flagMass p (fun ω => RodJoin visit T (η ⊔ ω) v u) := by
  let A (a : V) : Finset R := {rod v a}
  refine (flag_success_mono hp.1 hΔ hd).trans (flagMass_ge_of_groups
    (s := N) (A := A) (B := fun a => {a}) (visit := visit)
    hp hΔ (fun _ _ => singleton_nonempty _) (fun _ _ => by simp [A])
    (fun _ _ _ _ h => disjoint_singleton.mpr h) ?_ ?_ ?_)
  · intro a ha r hr
    rw [mem_singleton.mp hr]
    exact ⟨_,mem_singleton_self _,(D.chosen _ _ (hn _ ha).2.1).2⟩
  · intro r hr
    obtain ⟨a,_,hr⟩ := mem_biUnion.mp hr
    rw [mem_singleton.mp hr]
    exact D.load _ _
  · intro a ha ω h
    obtain ⟨ht,h₁,h₂⟩ := hn a ha
    exact (RodJoin.mono _ _ le_sup_right (D.join hv ht h₁ (h _ (mem_singleton_self _)))).trans
      (RodJoin.mono _ _ le_sup_left h₂)

end TFIMCKG
