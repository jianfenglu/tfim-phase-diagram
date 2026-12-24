module

public import TFIMCKG.NewResults.Tile.Ports
public import TFIMCKG.NewResults.Tile.Switch
public import TFIMCKG.NewResults.Load.Visitors

/-!
# A bottom-to-left passage crosses the bottom arm

Appendix J.6, p. 129, L5163–5172 and J.8.1, p. 135, L5287.
The arm consists of the first `a` rows and the central `b` columns.
The crossing takes place in that rectangle with each time level kept
distinct. A path to the left port must reach the final arm row before
it can use a bond leaving the rectangle.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable (a b M : ℕ)

/-- A spatial site in the bottom rectangle, with zero-based coordinates. -/
def plusArmSite (v : CylinderVertex (a+b+a) (a+b+a)) : Prop :=
  v.2.val < a ∧ a ≤ v.1.val ∧ v.1.val < a+b

/-- Retain precisely the occupied edges whose two rods lie in the arm. -/
def plusArmMask (P : CylinderShape (a+b+a) (a+b+a) M) : CylinderShape (a+b+a) (a+b+a) M :=
  fun e => P e && decide (plusArmSite a b (graphFKSrc cylinderSrc e).1 ∧
    plusArmSite a b (graphFKDst cylinderDst e).1)

theorem plusArmMask_eq_true {P : CylinderShape (a+b+a) (a+b+a) M} {e} :
    plusArmMask a b M P e = true ↔ P e = true ∧
      plusArmSite a b (graphFKSrc cylinderSrc e).1 ∧
      plusArmSite a b (graphFKDst cylinderDst e).1 := by
  rw [plusArmMask, Bool.and_eq_true_iff, decide_eq_true_eq]

theorem plusArmMask_mono : Monotone (plusArmMask a b M) := by
  intro P Q h e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨hp, hs, hd⟩ := (plusArmMask_eq_true a b M).mp he
  exact (plusArmMask_eq_true a b M).mpr ⟨Bool.le_iff_imp.mp (h e) hp, hs, hd⟩

/-- No spatial wrap label survives the arm restriction, even when the
input graph has occupied wrap edges. -/
theorem plusArmMask_spatial_step {P : CylinderShape (a+b+a) (a+b+a) M}
    (e : CylinderEdge (a+b+a) (a+b+a)) (t : Fin (M+1))
    (he : plusArmMask a b M P (.inl (e, t)) = true) :
    (cylinderDst e).1.val + (cylinderDst e).2.val =
      (cylinderSrc e).1.val + (cylinderSrc e).2.val + 1 := by
  have hs : plusArmSite a b (cylinderSrc e) := ((plusArmMask_eq_true a b M).mp he).2.1
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · change j.val < a ∧ a ≤ i.val ∧ i.val < a+b at hs
    change (finRotate (a+b+a) i).val + j.val = i.val + j.val + 1
    rw [finRotate_val_eq_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · change j.val < a ∧ a ≤ i.val ∧ i.val < a+b at hs
    change i.val + (finRotate (a+b+a) j).val = i.val + j.val + 1
    rw [finRotate_val_eq_mod, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem plusArmSite_of_low {v : CylinderVertex (a+b+a) (a+b+a)}
    (hv : plusSite a b v) (hl : v.2.val < a) : plusArmSite a b v :=
  ⟨hl, hv.resolve_right (fun h => hl.not_ge h.1)⟩

/-- A nonzero interaction incident to a site below the last arm row
cannot leave through a side or the bottom. -/
private theorem plusArmSite_step {K g : ℝ}
    (e : GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M)
    (he : plusTileCoupling a b M K g e ≠ 0) :
    (plusArmSite a b (graphFKSrc cylinderSrc e).1 →
      (graphFKSrc cylinderSrc e).1.2.val + 1 ≠ a → plusArmSite a b (graphFKDst cylinderDst e).1) ∧
    (plusArmSite a b (graphFKDst cylinderDst e).1 →
      (graphFKDst cylinderDst e).1.2.val + 1 ≠ a → plusArmSite a b (graphFKSrc cylinderSrc e).1) := by
  rcases e with ⟨e, t⟩ | v
  · have hj : plusSpatialCoupling a b K e ≠ 0 := fun hz =>
      he (by simp only [plusTileCoupling, graphFKCoupling, hz, zero_div])
    have hs : plusSite a b (cylinderSrc e) ∧ plusSite a b (cylinderDst e) := by
      by_contra hn
      exact hj (ite_eq_right hn)
    have hd : (cylinderDst e).2.val = (cylinderSrc e).2.val ∨
        (cylinderDst e).2.val = (cylinderSrc e).2.val + 1 := by
      have h := plusSpatialCoupling_step a b K e hj
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · exact Or.inl rfl
      · right
        change i.val + (finRotate (a+b+a) j).val = i.val + j.val + 1 at h
        change (finRotate (a+b+a) j).val = j.val + 1
        omega
    simp only [graphFKSrc, graphFKDst]
    constructor
    · intro h hn
      have := h.1
      exact plusArmSite_of_low a b hs.2 (by omega)
    · intro h _
      have := h.1
      exact plusArmSite_of_low a b hs.1 (by omega)
  · exact ⟨fun h _ => h, fun h _ => h⟩

variable [NeZero (a+b+a)]

/-- An internal physical connection from the bottom to row `a - 1`. -/
def plusArmCrossing (P : CylinderShape (a+b+a) (a+b+a) M) : Prop :=
  PortConnection (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (Set.range (plusBottom a b M))
    {v | plusArmSite a b v.1 ∧ v.1.2.val + 1 = a} (plusArmMask a b M P)

theorem plusArmCrossing_mono : Monotone (plusArmCrossing a b M) := by
  rintro P Q h ⟨x, hx, y, hy, hc⟩
  exact ⟨x, hx, y, hy, fkIntrinsicConnected_mono (plusArmMask_mono a b M h) hc⟩

/-- In an active tile, a physical bottom-to-left passage crosses the
bottom arm. If it did not, connectivity in the restricted graph from
the starting vertex would be a coloring constant along all open edges. -/
theorem plusArmCrossing_of_portConnection (ha : 1 ≤ a) (_hb : 1 ≤ b)
    {K g : ℝ} {P : CylinderShape (a+b+a) (a+b+a) M}
    (hP : ∀ e, P e = true → plusTileCoupling a b M K g e ≠ 0)
    (hconn : PortConnection (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Set.range (plusBottom a b M)) (Set.range (plusLeft a b M)) P) :
    plusArmCrossing a b M P := by
  obtain ⟨x, hx, y, hy, hc⟩ := hconn
  have hin : plusArmSite a b x.1 := by
    obtain ⟨p, rfl⟩ := hx
    exact plusArmSite_of_low a b (plusSite_bottom a b M p) ha
  have hout : ¬ plusArmSite a b y.1 := by
    obtain ⟨p, rfl⟩ := hy
    exact fun h => (Nat.le_add_right a p.1.val).not_gt h.1
  let reachable (v : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) :=
    plusArmSite a b v.1 ∧ fkIntrinsicConnected (graphFKSrc cylinderSrc)
      (graphFKDst cylinderDst) (plusArmMask a b M P) x v
  by_contra hn
  have hlow (v) (h : reachable v) : v.1.2.val + 1 ≠ a :=
    fun ht => hn ⟨x, hx, v, ⟨h.1, ht⟩, h.2⟩
  have hcol : fkColorCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      P (fun v => decide (reachable v)) := by
    intro e he
    obtain ⟨hf, hr⟩ := plusArmSite_step a b M e (hP e he)
    have hedge (hm : plusArmMask a b M P e = true) :
        fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (plusArmMask a b M P) (graphFKSrc cylinderSrc e) (graphFKDst cylinderDst e) :=
      Relation.EqvGen.rel _ _ ⟨e, hm, rfl, rfl⟩
    apply decide_eq_decide.mpr
    constructor
    · intro hs
      have hd := hf hs.1 (hlow _ hs)
      have hp := hedge ((plusArmMask_eq_true a b M).mpr ⟨he, hs.1, hd⟩)
      exact ⟨hd, Relation.EqvGen.trans _ _ _ hs.2 hp⟩
    · intro hd
      have hs := hr hd.1 (hlow _ hd)
      have hp := hedge ((plusArmMask_eq_true a b M).mpr ⟨he, hs, hd.1⟩)
      exact ⟨hs, Relation.EqvGen.trans _ _ _ hd.2 (Relation.EqvGen.symm _ _ hp)⟩
  have he := fkIntrinsicConnected_color_eq hcol hc
  have hr : reachable x := ⟨hin, Relation.EqvGen.refl _⟩
  exact hout (of_decide_eq_true (he.symm.trans (decide_eq_true hr))).1

end TFIMCKG
