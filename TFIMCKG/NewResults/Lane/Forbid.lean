module

public import TFIMCKG.NewResults.Lane.Shift
public import TFIMCKG.NewResults.Anchor.Span

/-!
# No second connection through the shifted chart

Appendix J.8.3, L5318. A flat configuration admits both spin labels.
In either chart the corresponding corrected spin is constant on each
physical component. Two endpoints on opposite sides of the new cut
cannot be connected in both charts, even if the paths overlap.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {L M : ℕ} [NeZero L] (o : CylinderVertex L L) (i : Bool)
  {U P : CylinderShape L L M} {k : ℕ}

def seam (i : Bool) (L M : ℕ) : CylinderShape L L M :=
  if i then transverseSwap L L M else horizontalSwap L L M

omit [NeZero L] in
private theorem rotate_correction (v u : Fin L) (h : (v-u).val + 1 < L) :
    decide (v.val < u.val) =
      (decide ((finRotate L v).val < u.val) ^^ decide (v.val+1 = L)) := by
  have hv := Fin.intCast_val_sub_eq_sub_add_ite v u
  rw [finRotate_val_eq_mod]
  by_cases hw : v.val+1 = L
  · rw [hw,Nat.mod_self]
    rw [decide_eq_true (show L = L from rfl),decide_eq_false (by omega : ¬ v.val < u.val),
      decide_eq_true (show 0 < u.val by split_ifs at hv <;> omega)]
    rfl
  rw [Nat.mod_eq_of_lt (by omega),decide_eq_false hw,Bool.xor_false]
  exact decide_eq_decide.mpr (by split_ifs at hv <;> omega)

omit [NeZero L] in
theorem correction_edge (e : CylinderMeshEdge L L M)
    (he : axis o i (graphFKSrc cylinderSrc e).1 + 1 < L) :
    correction o i (graphFKSrc cylinderSrc e).1 =
      (correction o i (graphFKDst cylinderDst e).1 ^^ seam i L M e) := by
  cases i <;> rcases e with ⟨⟨u,v⟩|⟨u,v⟩,t⟩|p
  · exact rotate_correction u o.1 he
  · exact (Bool.xor_false _).symm
  · exact (Bool.xor_false _).symm
  · exact (Bool.xor_false _).symm
  · exact rotate_correction v o.2 he
  exact (Bool.xor_false _).symm

abbrev clear (o : CylinderVertex L L) (i : Bool) := frame (axis o i) (axis o (!i))

omit [NeZero L] in
theorem corrected {a b : GraphFKVertex (CylinderVertex L L) M}
    {c : GraphFKVertex (CylinderVertex L L) M → Bool}
    (hc : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (seam i L M) U c)
    (hp : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (U ⊓ mask cylinderSrc cylinderDst (clear o i) M) a b) :
    (c a ^^ correction o i a.1) = (c b ^^ correction o i b.1) := by
  refine fkIntrinsicConnected_color_eq (s := fun p => c p ^^ correction o i p.1) ?_ hp
  intro e he
  obtain ⟨hu,hd⟩ := Bool.and_eq_true_iff.mp he
  have hs := (mask_internal cylinderSrc cylinderDst (clear o i) M e hd).1
  dsimp only
  rw [hc e hu,correction_edge o i e hs.1]
  generalize c _ = p
  generalize correction o i _ = q
  generalize seam i L M e = t
  cases p <;> cases q <;> cases t <;> rfl

theorem forbid (hk : k < L) {a b : GraphFKVertex (CylinderVertex L L) M}
    (ha : k ≤ axis o i a.1) (hb : axis o i b.1 < k)
    (hF : FlatBoth (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap L L M) (horizontalSwap L L M) U)
    (hp : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (U ⊓ mask cylinderSrc cylinderDst (clear o i) M) a b) :
    ¬ fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (U ⊓ mask cylinderSrc cylinderDst (clear (shift o i k) i) M) a b := by
  intro hq
  obtain ⟨c,hc⟩ : ∃ c, fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (seam i L M) U c := by
    cases i
    · exact hF.2
    exact hF.1
  have h := corrected o i hc hp
  have h' := corrected (shift o i k) i hc hq
  obtain ⟨t,ht⟩ := correction_shift o i k hk
  have h₁ := ht a.1
  have h₂ := ht b.1
  rw [decide_eq_false (not_lt.mpr ha)] at h₁
  rw [decide_eq_true hb] at h₂
  have cancel (p q r : Bool) : ((p ^^ q) ^^ (p ^^ r)) = (q ^^ r) := by
    cases p <;> cases q <;> cases r <;> rfl
  have he := congrArg₂ (fun p q : Bool => p ^^ q) h h'
  rw [cancel,cancel,h₁,h₂] at he
  cases t <;> contradiction

end TFIMCKG.Lane
