module

public import TFIMCKG.NewResults.Lane.Arm

/-!
# Longitudinal crossings in translated charts

Appendix J.8.4, p. 137, L5341. The bottom arm of quadrant zero crosses
vertically. Its quarter turn in quadrant one crosses horizontally in the
reverse direction. Transport just the occupied arm edges, with their time
indices, to the translated rectangle.
-/

public section
namespace TFIMCKG.Lane
open scoped Fin.NatCast

variable {L : ℕ} [NeZero L]

private theorem rotate_offset (x o : Fin L) (h : (x-o).val + 1 < L) :
    (finRotate L x - o).val = (x-o).val + 1 := by
  rw [finRotate_apply, show x + 1 - o = x - o + 1 by abel,
    ← finRotate_apply, finRotate_val_eq_mod, Nat.mod_eq_of_lt h]

/-- Deleting the final coordinate on each axis removes the chart seams. -/
theorem axis_grid (o : CylinderVertex L L) (i : Bool) :
    Grid cylinderSrc cylinderDst {v | axis o i v + 1 < L ∧ axis o (!i) v + 1 < L}
      (axis o i) (axis o (!i)) := by
  have h : Grid cylinderSrc cylinderDst
      {v | axis o false v + 1 < L ∧ axis o true v + 1 < L} (axis o false) (axis o true) := by
    constructor
    · intro a _ b _ hx hy
      exact Prod.ext (sub_left_inj.mp (Fin.ext hx)) (sub_left_inj.mp (Fin.ext hy))
    rintro (⟨x,y⟩|⟨x,y⟩) hs _
    · exact Or.inr (Or.inl ⟨rfl,Or.inl (rotate_offset x o.1 hs.1).symm⟩)
    exact Or.inr (Or.inr ⟨rfl,Or.inl (rotate_offset y o.2 hs.2).symm⟩)
  cases i
  · exact h
  exact h.swap.mono fun _ hv => ⟨hv.2,hv.1⟩

-- Both coordinates of an arm site are short of the seam of the tile.
private theorem arm_active (a b M : ℕ) (j : Fin 4)
    (e : CylinderMeshEdge (a+b+a) (a+b+a) M)
    (hs : plusArmSite a b (graphFKSrc cylinderSrc e).1)
    (hd : plusArmSite a b (graphFKDst cylinderDst e).1) :
    elbowActive a b M (.inl (j,e)) := by
  rcases e with ⟨e,t⟩|v
  · change plusArmSite a b (cylinderSrc e) at hs
    change plusArmSite a b (cylinderDst e) at hd
    change plusSpatialCoupling a b 1 e ≠ 0
    have hp : plusSite a b (cylinderSrc e) ∧ plusSite a b (cylinderDst e) :=
      ⟨Or.inl hs.2,Or.inl hd.2⟩
    rw [plusSpatialCoupling,ite_eq_left hp]
    rcases e with ⟨x,y⟩|⟨x,y⟩
    · change y.val < a ∧ a ≤ x.val ∧ x.val < a+b at hs
      change axialCoupling 1 0 x ≠ 0
      rw [axialCoupling,ite_eq_right (by omega)]
      exact one_ne_zero
    change y.val < a ∧ a ≤ x.val ∧ x.val < a+b at hs
    change axialCoupling 1 0 y ≠ 0
    rw [axialCoupling,ite_eq_right (by omega)]
    exact one_ne_zero
  exact Or.inl hs.2

-- Only occupied labels need to have the prescribed pair of endpoints.
-- This includes temporal loops, and either orientation of a spatial edge.
private theorem arm_pass (a b M : ℕ) [NeZero (a+b+a)] (ha : 1 ≤ a)
    (hL : 4*(a+b+a)+4 ≤ L) (z : CylinderVertex L L) (j : Fin 4)
    {H X Y : Set (CylinderVertex L L)}
    (hH : ∀ v, plusArmSite a b v → elbowSite a b z j v ∈ H)
    (hX : ∀ v, plusArmSite a b v → v.2.val = 0 → elbowSite a b z j v ∈ X)
    (hY : ∀ v, plusArmSite a b v → v.2.val + 1 = a → elbowSite a b z j v ∈ Y)
    {U : CylinderShape L L M} (hu : armTest a b M z j U) :
    Pass cylinderSrc cylinderDst U H X Y := by
  let F (v : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) :=
    (elbowSite a b z j v.1, v.2)
  let D : Set (GraphFKVertex (CylinderVertex L L) M) := Prod.fst ⁻¹' H
  obtain ⟨x,⟨p,rfl⟩,y,hy,hc⟩ := hu
  have hx : plusArmSite a b (plusBottom a b M p).1 :=
    ⟨ha,Nat.le_add_right _ _,Nat.add_lt_add_left p.1.isLt a⟩
  refine ⟨F (plusBottom a b M p),F y,hX _ hx rfl,hY _ hy.1 hy.2,
    hH _ hx,hH _ hy.1,?_⟩
  clear hy
  generalize plusBottom a b M p = x at hc ⊢
  induction hc with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    obtain ⟨hu,hs,hd⟩ := (plusArmMask_eq_true a b M).mp he
    have hp := (elbowEdge_endpoints a b M z hL hL _ (arm_active a b M j e hs hd)).2
    have ht : Glue.Step (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U
        (F (graphFKSrc cylinderSrc e)) (F (graphFKDst cylinderDst e))
        (elbowEdge a b M z (.inl (j,e))) := ⟨hu,hp.imp id And.symm⟩
    exact (ht.via (D := D) (hH _ hs) (hH _ hd)).path

private theorem cast_difference {u v : ℕ} (h : v ≤ u) :
    ((u - v : ℕ) : Fin L) = (u : Fin L) - (v : Fin L) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel h]

private theorem positive_offset {n : ℕ} (o q : Fin L) (c : ℕ) (v : Fin n)
    (hc : c ≤ v.val) (h : q.val + (v.val - c) < L) :
    (elbowPos (o + q - (c : Fin L) - 1) v - o).val = q.val + (v.val - c) := by
  have he : elbowPos (o + q - (c : Fin L) - 1) v - o =
      ((q.val + (v.val - c) : ℕ) : Fin L) := by
    rw [elbowPos,Nat.cast_succ,Nat.cast_add,cast_difference hc,Fin.cast_val_eq_self]
    abel
  rw [he,Fin.val_natCast,Nat.mod_eq_of_lt h]

private theorem negative_offset {n : ℕ} (o : Fin L) (d : ℕ) (v : Fin n)
    (hv : v.val ≤ d) (h : d < L) :
    (elbowNeg (o + (d : Fin L)) v - o).val = d - v.val := by
  have he : elbowNeg (o + (d : Fin L)) v - o = ((d - v.val : ℕ) : Fin L) := by
    rw [elbowNeg,cast_difference hv]
    abel
  rw [he,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]

/-- Fix one placement before inspecting the configuration. Its successful
arm test supplies a crossing in the requested translated rectangle. -/
theorem arm_placement (a b M : ℕ) [NeZero (a+b+a)] (o : CylinderVertex L L)
    (i : Bool) (l f : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hL : 4*(a+b+a)+4 ≤ L)
    (hl : l+a ≤ L) (hf : f+b ≤ L) :
    ∃ z : CylinderVertex L L, ∃ j : Fin 4, ∀ U : CylinderShape L L M, armTest a b M z j U →
      Pass cylinderSrc cylinderDst U
        {v | l ≤ axis o i v ∧ axis o i v < l+a ∧ f ≤ axis o (!i) v ∧ axis o (!i) v < f+b}
        {v | axis o i v = l} {v | axis o i v + 1 = l+a} := by
  let t : Fin L := ⟨f,(Nat.lt_add_of_pos_right hb).trans_le hf⟩
  let side (x : Fin L) := x + t - (a : Fin L) - 1
  have transverse (x : Fin L) (v : CylinderVertex (a+b+a) (a+b+a))
      (hv : plusArmSite a b v) :
      f ≤ (elbowPos (side x) v.1 - x).val ∧ (elbowPos (side x) v.1 - x).val < f+b := by
    obtain ⟨_,h₁,h₂⟩ := hv
    have h := positive_offset x t a v.1 h₁ (by change f + (v.1.val - a) < L; omega)
    change (elbowPos (side x) v.1 - x).val = f + (v.1.val - a) at h
    rw [h]
    omega
  cases i
  · let z : CylinderVertex L L := (o.1 + ((l+a-1 : ℕ) : Fin L),side o.2)
    have along (v : CylinderVertex (a+b+a) (a+b+a)) (hv : plusArmSite a b v) :
        axis o false (elbowSite a b z 1 v) = l+a-1 - v.2.val := by
      have := hv.1
      exact negative_offset o.1 (l+a-1) v.2 (by omega) (by omega)
    refine ⟨z,1,fun _ h => Pass.flip (arm_pass a b M ha hL z 1 ?_ ?_ ?_ h)⟩
    · intro v hv
      have := hv.1
      have he := along v hv
      exact ⟨by omega,by omega,transverse o.2 v hv⟩
    · intro v hv h₀
      change axis o false (elbowSite a b z 1 v) + 1 = l+a
      rw [along v hv,h₀]
      omega
    intro v hv he
    change axis o false (elbowSite a b z 1 v) = l
    rw [along v hv]
    omega
  let u : Fin L := ⟨l,(Nat.lt_add_of_pos_right ha).trans_le hl⟩
  let z : CylinderVertex L L := (side o.1,o.2 + u - 1)
  have along (v : CylinderVertex (a+b+a) (a+b+a)) (hv : plusArmSite a b v) :
      axis o true (elbowSite a b z 0 v) = l + v.2.val := by
    have := hv.1
    have h := positive_offset o.2 u 0 v.2 (Nat.zero_le _)
      (by change l + (v.2.val - 0) < L; omega)
    rw [Nat.cast_zero,sub_zero,Nat.sub_zero] at h
    exact h
  refine ⟨z,0,fun _ h => arm_pass a b M ha hL z 0 ?_ ?_ ?_ h⟩
  · intro v hv
    have := hv.1
    have he := along v hv
    exact ⟨by omega,by omega,transverse o.1 v hv⟩
  · intro v hv h₀
    change axis o true (elbowSite a b z 0 v) = l
    rw [along v hv,h₀,add_zero]
  intro v hv he
  change axis o true (elbowSite a b z 0 v) + 1 = l+a
  rw [along v hv,add_assoc,he]

end TFIMCKG.Lane
