module
public import TFIMCKG.OrderedAnnulusContactJoin

/-! Bounded conflict coloring for local tangential supports on a
cyclic perimeter. Half-circle splitting removes the wrap seam.
Each same-color class is given by an explicit residue, not by a
probabilistic random coloring. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedAnnulusPatchColor (L R : ℕ) (p : Fin (2*L)) : Bool × Fin (2*R+1) :=
  (decide (p.val < L),Fin.ofNat _ p.val)

theorem orderedAnnulusPatchColor_card (R : ℕ) :
    Fintype.card (Bool × Fin (2*R+1)) = 2*(2*R+1) := by simp

theorem orderedAnnulusPatchColor_gap {L R : ℕ} {p q : Fin (2*L)}
    (hpq : p.val < q.val) (h : orderedAnnulusPatchColor L R p = orderedAnnulusPatchColor L R q) :
    2*R+1 ≤ q.val-p.val ∧ q.val-p.val < L := by
  have hSameHalf := congrArg Prod.fst h
  have hSameMod : p.val ≡ q.val [MOD 2*R+1] := by
    unfold Nat.ModEq
    exact congrArg (fun c : Bool × Fin (2*R+1) => c.2.val) h
  have hd := (Nat.modEq_iff_dvd' hpq.le).mp hSameMod
  refine ⟨Nat.le_of_dvd (by omega) hd,?_⟩
  change decide (p.val<L) = decide (q.val<L) at hSameHalf
  have hp := p.isLt
  have hq := q.isLt
  by_cases hq' : q.val < L
  · omega
  · have hp' : ¬p.val < L := by
      intro hh
      simp [hh,hq'] at hSameHalf
    omega

/-- The support certificate for two patches may use either direction
around the perimeter. Same-color distinct centers cannot overlap
once the support radius is strictly below half the half-perimeter. -/
theorem orderedAnnulusPatchColor_disjoint {L R : ℕ} {E : Type*}
    (hL : 2*R < L) (support : Fin (2*L) → Finset E)
    (hOverlap : ∀ p q : Fin (2*L), p.val < q.val →
      (∃ e, e ∈ support p ∧ e ∈ support q) →
      q.val-p.val ≤ 2*R ∨ 2*L-(q.val-p.val) ≤ 2*R)
    {p q : Fin (2*L)} (hneq : p ≠ q)
    (hcolor : orderedAnnulusPatchColor L R p = orderedAnnulusPatchColor L R q) :
    Disjoint (support p) (support q) := by
  have hd (u v : Fin (2*L)) (hUV : u.val < v.val)
      (hc : orderedAnnulusPatchColor L R u = orderedAnnulusPatchColor L R v) :
      Disjoint (support u) (support v) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨h₁,h₂⟩ := orderedAnnulusPatchColor_gap hUV hc
    have hF := hOverlap u v hUV ⟨e,he,he'⟩
    omega
  have hne : p.val ≠ q.val := fun h => hneq (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · exact hd p q h hcolor
  · exact (hd q p h hcolor.symm).symm

end TFIMCKG
