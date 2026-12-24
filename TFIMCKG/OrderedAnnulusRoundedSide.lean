module
public import TFIMCKG.OrderedAnnulusAxisConnector

/-! Canonical clamping and rounding of one perimeter segment.
The main translated row chain remains at least the required
reference-box margin away from either corner. Only uniformly
bounded residual connectors are left after integer rounding. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusClamp (L pad x : ℕ) : ℕ := min (L-pad) (max pad x)

theorem orderedAnnulusClamp_mono (L pad : ℕ) : Monotone (orderedAnnulusClamp L pad) := by
  intro x y h
  exact min_le_min (le_refl _) (max_le_max (le_refl _) h)

theorem orderedAnnulusClamp_nonexpanding (L pad : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    orderedAnnulusClamp L pad y - orderedAnnulusClamp L pad x ≤ y-x := by
  unfold orderedAnnulusClamp
  omega

theorem orderedAnnulusClamp_ends {L pad x : ℕ} (hpad : pad+pad ≤ L) (hx : x ≤ L) :
    pad ≤ orderedAnnulusClamp L pad x ∧ orderedAnnulusClamp L pad x ≤ L-pad ∧
      x ≤ orderedAnnulusClamp L pad x+pad ∧ orderedAnnulusClamp L pad x ≤ x+pad := by
  unfold orderedAnnulusClamp
  omega

structure OrderedAnnulusRoundedSide (L pad α n step a b : ℕ) where
  clampedA : ℕ
  clampedB : ℕ
  blocks : ℕ
  start : ℕ
  stop : ℕ
  start_eq : start+α = clampedA
  stop_eq : stop = clampedA+blocks*step
  start_positive : 0 < start
  box_fits : start+blocks*step+n < L
  paid_length : blocks*step ≤ b-a
  short_gap : clampedB-stop < step
  start_move_left : a ≤ clampedA+pad
  start_move_right : clampedA ≤ a+pad
  end_move_left : b ≤ stop+pad+step
  end_move_right : stop ≤ b+pad

/-- Choosing pad to cover both sides of the reference box is enough
for every pair of noncorner contacts, including contacts too close
to a corner to use any seam chain at all. -/
def orderedAnnulusRoundedSide_cert {L pad α n step a b : ℕ}
    (hpad : pad+pad ≤ L) (hleft : α < pad) (hright : n < α+pad)
    (hstep : 0 < step) (hab : a ≤ b) (hb : b ≤ L) :
    OrderedAnnulusRoundedSide L pad α n step a b := by
  let A := orderedAnnulusClamp L pad a
  let B := orderedAnnulusClamp L pad b
  let blocks := (B-A)/step
  let start := A-α
  let stop := A+blocks*step
  have hA := orderedAnnulusClamp_ends (x:=a) hpad (hab.trans hb)
  have hB := orderedAnnulusClamp_ends (x:=b) hpad hb
  have hAB : A ≤ B := orderedAnnulusClamp_mono L pad hab
  have hΔ : B-A ≤ b-a := orderedAnnulusClamp_nonexpanding L pad hab
  have hD : (B-A)%step + blocks*step = B-A := by
    rw [Nat.mul_comm blocks step]
    exact Nat.mod_add_div (B-A) step
  have hNext : (B-A)%step < step := Nat.mod_lt _ hstep
  change pad ≤ A ∧ A ≤ L-pad ∧ a ≤ A+pad ∧ A ≤ a+pad at hA
  change pad ≤ B ∧ B ≤ L-pad ∧ b ≤ B+pad ∧ B ≤ b+pad at hB
  refine ⟨A,B,blocks,start,stop,?_,rfl,?_,?_,?_,?_,hA.2.2.1,hA.2.2.2,?_,?_⟩
  all_goals (try dsimp only [start,stop])
  all_goals omega

end TFIMCKG
