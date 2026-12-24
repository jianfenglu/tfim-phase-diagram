module

public import TFIMCKG.NewResults.Charge.Gap
public import TFIMCKG.NewResults.Mask.Lift

/-!
# Half-winding on a consistently labeled support

Appendix J.9.5, p. 142, L5415–5432. The first bit counts crossings
of one lift of the seam. Two sheet assignments differ by a constant
on every occupied component. The zero-charge test for the original
seam makes the count independent of the assignment.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (p : E → Bool)

def liftedSeam (c : SpinConfig V) (e : E) := p e && c (s e)

def liftBit (Q U : E → Bool) : ZMod 2 :=
  if hc : ∃ c, fkTwistCompatible s d p U c then
    seamCharge Q (liftedSeam s p hc.choose) else 0

variable [Fintype V] [DecidableEq V] {Q U : E → Bool} {x y : SpinConfig V}

theorem liftedSeam_charge_eq (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) (hu : Q ≤ U)
    (hx : fkTwistCompatible s d p U x) (hy : fkTwistCompatible s d p U y) :
    seamCharge Q (liftedSeam s p x) = seamCharge Q (liftedSeam s p y) := by
  have hc : fkColorCompatible s d (Q ⊔ U) (exteriorSpinXor x y) := by
    rw [sup_eq_right.mpr hu]
    intro e he
    simp only [exteriorSpinXor,hx e he,hy e he]
    exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _
  have h := supportNeutral_of_compatible s d hQ hu ⟨x,hx⟩ _ hc
  simp only [exteriorSpinXor,binaryBit_xor,mul_add,Finset.sum_add_distrib] at h
  simp only [seamCharge,liftedSeam,binaryBit_and,← mul_assoc]
  exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ h

theorem liftBit_eq (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) (hu : Q ≤ U)
    (hx : fkTwistCompatible s d p U x) :
    liftBit s d p Q U = seamCharge Q (liftedSeam s p x) := by
  have hc : ∃ c, fkTwistCompatible s d p U c := ⟨x,hx⟩
  rw [liftBit,dite_eq_left hc]
  exact liftedSeam_charge_eq s d p hQ hu hc.choose_spec hx

theorem liftBit_of_le {W : E → Bool} (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0)
    (hu : Q ≤ U) (hw : U ≤ W) (hx : fkTwistCompatible s d p W x) :
    liftBit s d p Q U = liftBit s d p Q W := by
  have hy : fkTwistCompatible s d p U x := fun e he => hx e (Bool.le_iff_imp.mp (hw e) he)
  exact (liftBit_eq s d p hQ hu hy).trans (liftBit_eq s d p hQ (hu.trans hw) hx).symm

end TFIMCKG
