module

public import TFIMCKG.NewResults.Lane.Patches

/-!
# A fixed finite list of translated windows

Appendix J.8.3, L5314–5318. Choose the coarse grid before the
elongation. For L=N*d there are N² origins, two directions and
two cut offsets. All dimensions are integral at every scale d.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical Fin.NatCast

variable {L M N d : ℕ} [NeZero L] {P : CylinderShape L L M}

abbrev Template (N : ℕ) := (Fin N × Fin N) × Bool × Bool

def corner (L d : ℕ) [NeZero L] (j : Fin N) : Fin L :=
  ((j.val*d : ℕ) : Fin L) - ((10*d : ℕ) : Fin L)

def origin (L d : ℕ) [NeZero L] (j : Template N) : CylinderVertex L L :=
  shift (corner L d j.1.1,corner L d j.1.2) j.2.1 (if j.2.2 then 15*d else 5*d)

theorem exists_corner (hd : 1 ≤ d) (hN : L = N*d) (hL : 50*d ≤ L) (u : Fin L) :
    ∃ j : Fin N, 10*d ≤ (u-corner L d j).val ∧ (u-corner L d j).val < 11*d := by
  have hj : u.val / d < N := (Nat.div_lt_iff_lt_mul hd).mpr (hN ▸ u.isLt)
  let j : Fin N := ⟨u.val/d,hj⟩
  have h₁ : j.val*d ≤ u.val := Nat.div_mul_le_self ..
  have h₂ : u.val < j.val*d + d := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  refine ⟨j,?_⟩
  have hu : ((j.val*d : ℕ) : Fin L).val = j.val*d := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [corner,show u - (((j.val*d : ℕ) : Fin L) - ((10*d : ℕ) : Fin L)) =
    u - ((j.val*d : ℕ) : Fin L) + ((10*d : ℕ) : Fin L) by abel,Fin.val_add_eq_ite,
    Fin.sub_val_of_le (show ((j.val*d : ℕ) : Fin L) ≤ u by rw [Fin.le_def,hu]; exact h₁),
    hu,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem select (hd : 1 ≤ d) (hN : L = N*d) (hL : 50*d ≤ L)
    {r : ℕ} (hr : 20*d ≤ r) (h : PhysicalSpan r P) :
    ∃ j : Template N, ∃ X Y, Targets (origin L d j) j.2.1 d P X Y := by
  obtain ⟨u,v,a,b,hp,hb⟩ := h
  obtain ⟨i,hi⟩ := exists_corner hd hN hL u.1.1
  obtain ⟨j,hj⟩ := exists_corner hd hN hL u.1.2
  let o : CylinderVertex L L := (corner L d i,corner L d j)
  have h₀ : ∀ e : Bool, 10*d ≤ axis o e u.1 ∧ axis o e u.1 < 11*d := by
    rintro (_|_)
    · exact hi
    exact hj
  obtain ⟨e,k,hk,p,q,ht,hu,hv⟩ := window o hd hL hp ((Int.ofNat_le.mpr hr).trans hb) h₀
  have hx := targets o e hd hL hk ht hu hv
  rcases hk with rfl|rfl
  · exact ⟨((i,j),e,false),hx⟩
  exact ⟨((i,j),e,true),hx⟩

end TFIMCKG.Lane
