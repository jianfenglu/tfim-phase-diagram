module
public import TFIMCKG.DisorderedAdaptiveStopping
public import TFIMCKG.DisorderedLatticeCollar
/-! The exact stopping geometry from Supplement Proposition 2.4:
n=floor(r/[4(L+1)]), W the radius-floor(r/3) ball. Used sites
and the entire outer collar of W stay in the unperturbed region. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedExploration_distance {V : Type*} (d : V→V→ℕ)
    (hTri : ∀ a b c,d a c≤d a b+d b c) (a₀ : V)
    (H : ℕ→Finset V) (r₀ L : ℕ)
    (hInit : ∀ z∈H 0,d a₀ z≤r₀)
    (hStep : ∀ j z, z∈H (j+1) → ∃ y∈H j,d y z≤L+1) :
    ∀ j z,z∈H j → d a₀ z≤r₀+j*(L+1) := by
  intro j
  induction j with
  | zero => simpa using hInit
  | succ j ih =>
    intro z hz
    obtain ⟨y,hy,hd⟩ := hStep j z hz
    exact (hTri a₀ y z).trans ((Nat.add_le_add (ih y hy) hd).trans_eq (by ring))

theorem disorderedStoppingRadius_budget (r r₀ L : ℕ) (hr : 12*r₀≤r) :
    r₀+(r/(4*(L+1)))*(L+1)≤r/3 := by
  have hbig := Nat.div_mul_le_self r (4*(L+1))
  have htotal : 4*((r/(4*(L+1)))*(L+1))≤r := by
    simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hbig
  omega

theorem disorderedStopping_used_ball {V : Type*} (d : V→V→ℕ)
    (hTri : ∀ a b c,d a c≤d a b+d b c) (a₀ : V)
    (H : ℕ→Finset V) (r r₀ L : ℕ) (hr : 12*r₀≤r)
    (hInit : ∀ z∈H 0,d a₀ z≤r₀)
    (hStep : ∀ j z,z∈H (j+1) → ∃ y∈H j,d y z≤L+1)
    (j : ℕ) (hj : j<r/(4*(L+1))) (y z : V) (hy : y∈H j) (hz : d y z≤L+1) :
    d a₀ z≤r/3 := by
  have hy' := disorderedExploration_distance d hTri a₀ H r₀ L hInit hStep j y hy
  have hmul := Nat.mul_le_mul_right (L+1) (Nat.succ_le_of_lt hj)
  have hM := disorderedStoppingRadius_budget r r₀ L hr
  have hh := (hTri a₀ y z).trans (Nat.add_le_add hy' hz)
  rw [show r₀+j*(L+1)+(L+1)=r₀+(j+1)*(L+1) by ring] at hh
  exact hh.trans ((Nat.add_le_add_left hmul r₀).trans hM)

theorem disorderedStopping_collar_unperturbed {V : Type*}
    (d : V→V→ℕ) (a₀ : V) (C : Finset V) (r : ℕ) (hr : 2≤r)
    (hFar : ∀ z∈C,r≤d a₀ z) {z : V} (hz : d a₀ z≤r/3+1) : z∉C := by
  intro h
  have hh := hFar z h
  omega

end TFIMCKG
