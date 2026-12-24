module

public import TFIMCKG.NewResults.Reflection.Remapping
public import TFIMCKG.NewResults.Quantile.Remap

/-!
# Cross contacts on the two projected families

Appendix J.3.1–2, L4972–5008. The sign and translation act only on
the second color. A single permutation works for all partners of an
anchor, with a possibly different exceptional set for each partner.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type} {w h M : ℕ} [NeZero w] (color : V → Bool) (P : V → CylinderShape w h M)

def movedTrace (z : Bool × Fin w) (v : V) : CylinderShape w h M :=
  if color v then shiftShape z h M (P v) else P v

def crossContact (z : Bool × Fin w) (v u : V) : Prop :=
  color v ≠ color u ∧ traceContact (movedTrace color P z v) (movedTrace color P z u)

def crossHub (z : Bool × Fin w) (v u : V) : Prop :=
  color v ≠ color u ∧ traceHub (movedTrace color P z v) (movedTrace color P z u)

theorem crossContact.symmetric (z : Bool × Fin w) (v u : V)
    (hc : crossContact color P z v u) : crossContact color P z u v :=
  ⟨hc.1.symm,hc.2.symm⟩

theorem crossHub.ne (z : Bool × Fin w) (v u : V)
    (hc : crossHub color P z v u) : v ≠ u := fun e => hc.1 (congrArg color e)

variable [NeZero h]

theorem crossHub.remap (hp : ∀ v, ChargedTrace (P v)) (v : V) :
    ∃ σ : Equiv.Perm (Bool × Fin w), ∀ u,
      ∃ D : Finset (Bool × Fin w), D.card ≤ 4 * missedCuts horizontalCut (P v) + 4 ∧
        ∀ z ∉ D, color v ≠ color u → ¬ crossContact color P z v u →
          crossHub color P (σ z) v u := by
  cases hv : color v with
  | false =>
    obtain ⟨σ,hσ⟩ := (hp v).anchor_remap
    refine ⟨σ,fun u => ?_⟩
    obtain ⟨D,hD,hr⟩ := hσ _ (hp u)
    refine ⟨D,hD,fun z hz hn he => ⟨by rw [hv];exact hn,?_⟩⟩
    have hu : color u = true := by simpa using hn.symm
    have he' : ¬ traceContact (P v) (shiftShape z h M (P u)) := by
      simpa [crossContact,movedTrace,hv,hu] using he
    simpa [movedTrace,hv,hu] using hr z hz he'
  | true =>
    obtain ⟨σ,hσ⟩ := (hp v).moving_remap
    refine ⟨σ,fun u => ?_⟩
    obtain ⟨D,hD,hr⟩ := hσ _ (hp u)
    refine ⟨D,hD,fun z hz hn he => ⟨by rw [hv];exact hn,?_⟩⟩
    have hu : color u = false := by simpa using hn.symm
    have he' : ¬ traceContact (shiftShape z h M (P v)) (P u) := by
      simpa [crossContact,movedTrace,hv,hu] using he
    simpa [movedTrace,hv,hu] using (hr z hz fun hc => he' hc.symm).symm

theorem many_crossHub_shifts [Fintype V] {m k : ℕ} {B : ℝ}
    (hm : 0 < m) (hk : 1 < k) (hm' : (m:ℝ) ≤ Real.exp (B*k))
    (hp : ∀ v, ChargedTrace (P v))
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2*m)
    (hmiss : ∀ v, 1000000 * Fintype.card V * (4 * missedCuts horizontalCut (P v) + 4) ≤ 2*w) :
    Fintype.card (Bool × Fin w) ≤ 1000000 * (univ.filter fun z =>
      contactAlternative m (contactScale B k) (crossContact color P z) (crossHub color P z)).card := by
  choose σ hσ using crossHub.remap color P hp
  choose D hd hr using hσ
  refine many_contact_alternatives_of_pairs color _ _ hm hsize
    (crossContact.symmetric color P) (crossHub.ne color P) σ D ?_ hr hk hm'
  intro v u
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (hd v u)).trans (hmiss v)

end TFIMCKG
