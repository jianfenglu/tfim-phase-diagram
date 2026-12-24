module

public import TFIMCKG.NewResults.Reflection.Action
public import TFIMCKG.NewResults.Reflection.Chart
public import TFIMCKG.NewResults.Reflection.Flow

/-!
# Reflections of winding classes

Appendix J.3.2, L4986–4994. The permutation used at a nonvertical
anchor flips just the sign. A missed partner has parallel winding,
so the reflected pair has a nonzero determinant.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ} {P Q : CylinderShape w h M}

def flipOrientation : Equiv.Perm (Bool × Fin w) :=
  Function.Involutive.toPerm (fun z => (!z.1,z.2)) (by rintro ⟨b,t⟩; simp)

theorem flipOrientation_apply (z : Bool × Fin w) :
    flipOrientation z = (!z.1,z.2) := rfl

variable [NeZero w]

def reflectAt (a : ℤ) : Equiv.Perm (Bool × Fin w) :=
  Function.Involutive.toPerm (fun z => (!z.1,(2*a) • (1:Fin w) - z.2))
    (by rintro ⟨b,t⟩; simp)

theorem reflectAt_apply (a : ℤ) (z : Bool × Fin w) :
    reflectAt a z = (!z.1,(2*a) • (1:Fin w) - z.2) := rfl

theorem ZeroHorizontalWinding.shift (z : Bool × Fin w) (hp : ZeroHorizontalWinding P) :
    ZeroHorizontalWinding (shiftShape z h M P) := by
  intro x l p
  obtain ⟨_,q⟩ := p.trace
  have hr := q.shift (inverseShift z)
  rw [shiftShape_inverseShift_shiftShape] at hr
  have he := hp _ _ hr.projected
  split at he <;> simpa using he

theorem zeroHorizontalWinding_shift_iff (z : Bool × Fin w) :
    ZeroHorizontalWinding (shiftShape z h M P) ↔ ZeroHorizontalWinding P := by
  refine ⟨fun ht => ?_,ZeroHorizontalWinding.shift z⟩
  simpa only [shiftShape_inverseShift_shiftShape] using ht.shift (inverseShift z)

variable [NeZero h]

theorem traceHub_flipOrientation (hp : ¬ ZeroHorizontalWinding P) (hq : ChargedTrace Q)
    (z : Bool × Fin w) (hm : ¬ traceContact P (shiftShape z h M Q)) :
    traceHub P (shiftShape (flipOrientation z) h M Q) := by
  unfold ZeroHorizontalWinding at hp
  push Not at hp
  obtain ⟨x,a,p,ha⟩ := hp
  obtain ⟨b,r⟩ := p.trace
  obtain ⟨c,d,s,hd⟩ := hq.vertical
  refine traceHub_of_flip (show traceDisplacement P a b from ⟨x,r⟩)
    ha (s.shift z) hd ?_ hm
  have h := s.shift (flipOrientation z)
  cases hz : z.1 <;> simpa [flipOrientation_apply,hz] using h

theorem vertical_partner_of_miss (hp : ChargedTrace P) (hz : ZeroHorizontalWinding P)
    (z : Bool × Fin w) (hm : ¬ traceContact P (shiftShape z h M Q)) :
    ZeroHorizontalWinding Q := by
  obtain ⟨_,_,p,hn⟩ := hp.vertical
  exact (zeroHorizontalWinding_shift_iff z).mp (hz.of_miss p hn hm)

end TFIMCKG
