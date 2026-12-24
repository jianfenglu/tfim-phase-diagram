module

public import TFIMCKG.NewResults.Reflection.Slope
public import TFIMCKG.NewResults.Reflection.Synchronized

/-!
# Two lattice contacts separated by one period

Appendix J.3.2, L5003–5008. Their two relative lift coordinates
differ by exactly one period. Join the contacts in the first shape
and return through the shifted second shape. The resulting walk
has horizontal degree one, irrespective of its vertical degree.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Fin.NatCast

def reflectionSign (b : Bool) : ℤ := if b then -1 else 1

theorem reflectionSign_cases (b : Bool) : reflectionSign b = 1 ∨ reflectionSign b = -1 := by
  cases b <;> decide

theorem reflectionSign_not (b : Bool) : reflectionSign (!b) = -reflectionSign b := by
  cases b <;> decide

variable {w h M : ℕ} [NeZero w] {P Q : CylinderShape w h M}
    {x u y v : CylinderVertex w h}
    (A : HorizontalChart P) (B : HorizontalChart Q)

theorem matchedLevel.eq_shift (hm : matchedLevel P Q x u) (z : Bool × Fin w)
    (he : (A.pos x - reflectionSign z.1 * B.pos u) • (1:Fin w) = z.2) :
    x = shiftRod z u := by
  rw [shiftRod_apply]
  apply Prod.ext
  · dsimp only
    cases hz : z.1 <;>
      simp only [hz,reflectionSign,Bool.false_eq_true,↓reduceIte,neg_one_mul,
        one_mul,sub_zsmul,neg_smul,A.residue _ hm.1,B.residue _ hm.2.1] at he ⊢ <;>
      rw [← he] <;> abel
  exact hm.2.2

theorem matchedLevel.contact (hm : matchedLevel P Q x u) (z : Bool × Fin w)
    (he : (A.pos x - reflectionSign z.1 * B.pos u) • (1:Fin w) = z.2) :
    traceContact P (shiftShape z h M Q) := by
  refine ⟨x,hm.1,?_⟩
  rw [hm.eq_shift A B z he]
  exact (visitsRod_shiftShape z u Q).mpr hm.2.1

theorem HorizontalChart.closed_of_double (hp : ChargedTrace P) (hq : ChargedTrace Q)
    (hu : matchedLevel P Q x u) (hv : matchedLevel P Q y v)
    (z : Bool × Fin w)
    (hr : (A.pos x - reflectionSign z.1 * B.pos u) • (1:Fin w) = z.2)
    (hd : A.pos y - reflectionSign z.1 * B.pos v =
      (A.pos x - reflectionSign z.1 * B.pos u) + w) :
    ∃ b, traceDisplacement (P ⊔ shiftShape z h M Q) w b := by
  have hr' : (A.pos y - reflectionSign z.1 * B.pos v) • (1:Fin w) = z.2 := by
    rw [hd,add_zsmul,hr,natCast_zsmul,nsmul_one,Fin.natCast_self,add_zero]
  obtain ⟨_,p⟩ := A.join hp hu.1 hv.1
  obtain ⟨_,q⟩ := B.join hq hv.2.1 hu.2.1
  have hq' := q.shift z
  rw [← hu.eq_shift A B z hr,← hv.eq_shift A B z hr'] at hq'
  have hs := (p.mono (le_sup_left (a := P) (b := shiftShape z h M Q))).append
    (hq'.mono le_sup_right)
  have he : A.pos y - A.pos x +
      (if z.1 then -(B.pos u - B.pos v) else B.pos u - B.pos v) = (w:ℤ) := by
    cases hz : z.1 <;> simp [reflectionSign,hz] at hd ⊢ <;> omega
  rw [he] at hs
  exact ⟨_,x,hs⟩

theorem HorizontalChart.hub_of_double [NeZero h] (hp : ChargedTrace P) (hq : ChargedTrace Q)
    (hz : ZeroHorizontalWinding P)
    (hu : matchedLevel P Q x u) (hv : matchedLevel P Q y v)
    (z : Bool × Fin w)
    (hr : (A.pos x - reflectionSign z.1 * B.pos u) • (1:Fin w) = z.2)
    (hd : A.pos y - reflectionSign z.1 * B.pos v =
      (A.pos x - reflectionSign z.1 * B.pos u) + w) :
    traceHub P (shiftShape z h M Q) := by
  obtain ⟨a,b,⟨t,p⟩,hb⟩ := hp.vertical
  have ha := hz _ _ p.projected
  obtain ⟨d,r⟩ := A.closed_of_double B hp hq hu hv z hr hd
  have hp' : traceDisplacement P a b := ⟨_,p⟩
  refine ⟨hu.contact A B z hr,a,b,w,d,hp'.mono le_sup_left,r,?_⟩
  rw [ha,zero_mul]
  exact (mul_ne_zero hb (by exact_mod_cast NeZero.ne w)).symm

end TFIMCKG
