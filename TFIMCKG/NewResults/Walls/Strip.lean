module

public import TFIMCKG.NewResults.Walls.Band
import Mathlib.Data.Fin.Rev

/-!
# Finite strips between two fixed exterior columns

K.3, pp. 147–150. The width counts variable columns. Half of every
internal spatial interaction is assigned to each endpoint. The two
fixed columns act at full strength, even if the width is one.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n w h M : ℕ} {b c d : Boundary}

/-- Local energy in the strip with fields `a` and `r` in units of K. -/
def stripSite (d : Boundary) (K g a r : ℝ) (z : Fin w × Fin h → SlabTrace M)
    (i : Fin w) (j : Fin h) :=
  rodTimeAction g (z (i,j)) +
    (((∑ k, if coordinateNeighbor .free i k then traceProduct K (z (i,j)) (z (k,j)) / 2 else 0) +
      (if i.val = 0 then traceField K (z (i,j)) * a else 0) +
      (if i.val + 1 = w then traceField K (z (i,j)) * r else 0)) +
      ∑ l, if coordinateNeighbor d j l then traceProduct K (z (i,j)) (z (i,l)) / 2 else 0)

def stripAction (d : Boundary) (K g a r : ℝ) (z : Fin w × Fin h → SlabTrace M) :=
  ∑ x : Fin w × Fin h, stripSite d K g a r z x.1 x.2

/-- Log partition of a strip, with uniform reference on all slots. -/
def stripLogZ (d : Boundary) (K g : ℝ) (M w h : ℕ) (a r : ℝ) :=
  logMeanExp (stripAction (w := w) (h := h) (M := M) d K g a r)

/-- Aligned versus opposite wall cost on the finite grid. -/
def stripWall (d : Boundary) (K g : ℝ) (M w h : ℕ) :=
  stripLogZ d K g M w h 1 1 - stripLogZ d K g M w h 1 (-1)

namespace BlockAxis

variable (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)

def overlap :=
  blockRectangle turn A.full B.full \
    (blockRectangle turn (A.core false) B.full ∪ blockRectangle turn (A.core true) B.full)

theorem point_overlap (x : Fin n × Fin h) :
    A.point B turn x ∈ A.overlap B turn ↔
      x.1 ∉ blockAxisCore n c false ∧ x.1 ∉ blockAxisCore n c true := by
  simp [overlap,A.point_mem,A.point_core]

def pins (s : ℝ) := wallPin (blockRectangle turn (A.core false) B.full)
    (blockRectangle turn (A.core true) B.full) s

theorem point_pins {x : Fin n × Fin h} {side : Bool}
    (hx : x.1 ∈ blockAxisCore n c side) (s : ℝ) :
    A.pins B turn s (A.point B turn x) = if side then s else 1 := by
  have hd := A.rectangle_disjoint B turn
  have ht := (A.point_core B turn x side).mpr hx
  cases side
  · simp [pins,wallPin,ht,Finset.disjoint_left.mp hd ht]
  · simp [pins,wallPin,ht,Finset.disjoint_right.mp hd ht]

theorem wallNeighbor_support (K s : ℝ) (z : Site L → SlabTrace M) (i j : Site L)
    (hj : j ∉ blockRectangle turn A.full B.full) :
    wallNeighbor K (A.overlap B turn) (A.pins B turn s) z i j = 0 := by
  have hn (side : Bool) : j ∉ blockRectangle turn (A.core side) B.full :=
    fun h => hj (blockRectangle_mono turn (A.core_subset side) h)
  simp [wallNeighbor,overlap,hj,pins,wallPin,hn]

end BlockAxis

namespace WallBand

/-- A full interval of the overlap bracketed by opposite cores. -/
structure Spans (R : WallBand n c w) (rev : Bool) : Prop where
  interior : ∀ i, R.posEmb i ∉ blockAxisCore n c false ∧ R.posEmb i ∉ blockAxisCore n c true
  before : R.left ∈ blockAxisCore n c rev
  after : R.right ∈ blockAxisCore n c (!rev)

variable (R : WallBand n c w) (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)

def chart : Fin w × Fin h ↪ Site L :=
  (R.posEmb.prodMap (Function.Embedding.refl _)).trans (A.point B turn)

theorem stripSite_eq {rev : Bool} (hr : R.Spans rev) (hh : 2 ≤ h)
    (K g s : ℝ) (z : Site L → SlabTrace M) (i : Fin w) (j : Fin h) :
    wallSite K g (A.overlap B turn) (A.pins B turn s) z b (R.chart A B turn (i,j)) =
      stripSite d K g (if rev then s else 1) (if !rev then s else 1)
        (z ∘ R.chart A B turn) i j := by
  let x := A.point B turn (R.posEmb i,j)
  let F := wallNeighbor K (A.overlap B turn) (A.pins B turn s) z x
  have hint (k : Fin w) (l : Fin h) :
      F (A.point B turn (R.posEmb k,l)) =
        traceProduct K (z x) (z (R.chart A B turn (k,l))) / 2 := by
    have hm := (A.point_overlap B turn (R.posEmb k,l)).mpr (hr.interior k)
    simp only [F,wallNeighbor,hm,↓reduceIte]
    rfl
  have hpin (k : Fin n) (u : Bool) (hk : k ∈ blockAxisCore n c u) :
      F (A.point B turn (k,j)) = traceField K (z x) * (if u then s else 1) := by
    have hm : A.point B turn (k,j) ∉ A.overlap B turn := by
      rw [A.point_overlap]
      cases u <;> simp [hk]
    simp only [F,wallNeighbor,hm,↓reduceIte,A.point_pins B turn (x := (k,j)) hk s]
  have hs := A.sum_adjacent_point B turn (by have := R.room; omega) hh (R.posEmb i) j F
    (A.wallNeighbor_support B turn K s z x)
  rw [R.sum_neighbor i (fun k => F (A.point B turn (k,j))),
    hpin _ _ hr.before, hpin _ _ hr.after] at hs
  simp only [hint] at hs
  exact congrArg (rodTimeAction g (z x) + ·) hs

theorem sum_chart {rev : Bool} (hr : R.Spans rev) (hh : 2 ≤ h)
    (K g s : ℝ) (z : Site L → SlabTrace M) :
    (∑ x ∈ Finset.univ.map (R.chart A B turn),
      wallSite K g (A.overlap B turn) (A.pins B turn s) z b x) =
      stripAction d K g (if rev then s else 1) (if !rev then s else 1)
        (z ∘ R.chart A B turn) := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => R.stripSite_eq A B turn hr hh K g s z t.1 t.2

end WallBand

/-- A reversal of the longitudinal axis interchanges the two external fields. -/
theorem stripLogZ_swap (d : Boundary) (K g : ℝ) (M w h : ℕ) (a r : ℝ) :
    stripLogZ d K g M w h a r = stripLogZ d K g M w h r a := by
  let e := (Fin.revPerm (n := w)).prodCongr (Equiv.refl (Fin h))
  refine logMeanExp_equiv (Equiv.arrowCongr e (Equiv.refl (SlabTrace M))) _ _ fun z => ?_
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨i,j⟩
  let z' := (Equiv.arrowCongr e (Equiv.refl (SlabTrace M))) z
  have he (i : Fin w) (j : Fin h) : z' (i.rev,j) = z (i,j) :=
    by change z (e.symm (e (i,j))) = _; rw [e.symm_apply_apply]
  have hs :
      (∑ k, if coordinateNeighbor .free i k then traceProduct K (z (i,j)) (z (k,j)) / 2 else 0) =
      (∑ k, if coordinateNeighbor .free i.rev k then
        traceProduct K (z' (i.rev,j)) (z' (k,j)) / 2 else 0) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    have hn : coordinateNeighbor .free i.rev k.rev = coordinateNeighbor .free i k := by
      rw [Bool.eq_iff_iff,coordinateNeighbor,coordinateNeighbor,decide_eq_true_eq,decide_eq_true_eq]
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply,he,hn]
  change stripSite d K g a r z i j = stripSite d K g r a z' i.rev j
  have h0 : i.rev.val = 0 ↔ i.val + 1 = w := by rw [Fin.val_rev]; omega
  have h1 : i.rev.val + 1 = w ↔ i.val = 0 := by rw [Fin.val_rev]; omega
  simp only [stripSite,hs,h0,h1,he]
  ring

end TFIMCKG
