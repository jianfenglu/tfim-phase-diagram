module

public import TFIMCKG.NewResults.Charge.Fourier
public import TFIMCKG.NewResults.Currents.Parts

/-!
# Components of nonzero total charge

Appendix I.6.1, p. 115, L4751–4755. For the contact argument it
suffices to count components of nonzero aggregate charge. A component
with two cancelling odd cycles need not be joined to any hub.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V] (s d : E → V) (Q p : E → Bool)

def chargedCount : ℕ :=
  Fintype.card {i : OddPart s d Q // partCharge s d Q p i ≠ 0}

theorem chargedCount_eq_card :
    chargedCount s d Q p = (Finset.univ.filter fun i => partCharge s d Q p i ≠ 0).card :=
  Fintype.card_subtype _

theorem seamCharge_eq_chargedCount :
    seamCharge Q p = (chargedCount s d Q p : ZMod 2) := by
  rw [← partCharge_total s d Q p,chargedCount_eq_card]
  have he (i : OddPart s d Q) : partCharge s d Q p i =
      if partCharge s d Q p i ≠ 0 then 1 else 0 := by
    rcases simonBit_eq_zero_or_one (partCharge s d Q p i) with h|h <;> simp [h]
  exact (Finset.sum_congr rfl fun i _ => he i).trans (Finset.sum_boole _ _)

end TFIMCKG
