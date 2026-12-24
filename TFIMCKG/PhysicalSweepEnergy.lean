module
public import TFIMCKG.PhysicalChebyshevSignal
public import Mathlib.Data.List.FinRange

/-! # Detectability for the same ordered physical sweep as in the flag walk
Unroll the application order, identify it with an actual operator product,
and charge each physical cell exactly once. This makes equation (14)
directly composable with the Chebyshev signal.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace ComplexOrder
variable {L r : ℕ}

private def sweepSeq {V I : Type*} (q : I→V→V) (f : ℕ→I) (v : V) : ℕ→V
  | 0 => v
  | j+1 => q (f j) (sweepSeq q f v j)

private theorem sweepSeq_eq_prod {I : Type*} (q : I→TFIMCellOp L) (f : ℕ→I) (v : TFIMCellHilbert L) (n : ℕ) :
    sweepSeq (fun i x => q i x) f v n = (((List.ofFn fun j : Fin n => q (f j)).reverse).prod) v := by
  induction n with
  | zero => simp [sweepSeq]
  | succ n ih =>
    rw [sweepSeq,ih,List.ofFn_succ']; simp [List.concat_eq_append,mul_apply_eq_comp]

/-- True cell energy bound at the output of the very same positive-
contraction product that defines the walk. Every cell must occur once. -/
theorem tfim_cut_sweep_energy_at (K g B : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (c : List (List (SpinCellLabel L r))) (hnd : c.flatten.Nodup)
    (hall : ∀u : SpinCellLabel L r, u∈c.flatten)
    (hq : ∀u : SpinCellLabel L r,
      let q := physicalCellUpdate hr hL u (B*(((2*r)^2:ℕ):ℝ))⁻¹ (fun x => tfimSiteCutParent L b K g x r)
      0≤q ∧ ‖q‖≤1) (v : TFIMCellHilbert L) :
    let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
    let q := fun u => physicalCellUpdate hr hL u k (fun x => tfimSiteCutParent L b K g x r)
    let Z := tfimCutSweep b hr hL K g B c v
    (∑ u : SpinCellLabel L r, (inner ℂ Z ((1-q u) Z)).re) ≤ (((29^2+1:ℕ):ℝ))^2*(‖v‖^2-‖Z‖^2) := by
  let l := c.flatten.reverse
  let n := l.length
  let u₀ : Fin (L/r) := ⟨0,Nat.div_pos hL hr⟩
  let f := fun j : ℕ => if h:j<l.length then l[j] else (u₀,u₀)
  have hlist : (List.ofFn (fun i : Fin n => f i))=l := by
    change List.ofFn (fun i : Fin l.length => if h:i.val<l.length then l[i.val] else (u₀,u₀)) = l
    simpa only [dite_eq_left,Fin.isLt] using (List.ofFn_getElem (xs:=l))
  have hrev : l.Nodup := by simpa [l] using hnd
  have hinj : Function.Injective (fun j : Fin n => f j) := List.nodup_ofFn.mp (hlist ▸ hrev)
  let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hL u k (fun x => tfimSiteCutParent L b K g x r)
  let y := sweepSeq (fun i x => q i x) f v
  have hy : ∀j,y (j+1) = q (f j) (y j) := fun _ => rfl
  let Z := tfimCutSweep b hr hL K g B c v
  have hend : y n = Z := by
    rw [show y n = _ from sweepSeq_eq_prod q f v n]
    have hlq : (List.ofFn fun j : Fin n => q (f j)) = l.map q := by rw [← hlist,List.map_ofFn];rfl
    rw [hlq]; change ((c.flatten.reverse.map q).reverse.prod) v=(c.flatten.map q).prod v; simp
  have he := tfim_physical_soft_detectability_at K g hr hL b k n f hinj y hq hy
  change (∑ j ∈ Finset.range n, (inner ℂ (y n) ((1-q (f j)) (y n))).re) ≤ _ at he
  rw [hend] at he
  let e := fun u => (inner ℂ Z ((1-q u) Z)).re
  have hsum : (∑ j∈Finset.range n, e (f j)) = ∑u, e u := by
    rw [← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
    change (List.ofFn (fun j : Fin n => e (f j))).sum = _
    have he' : (List.ofFn fun j : Fin n => e (f j)) = l.map e := by rw [← hlist,List.map_ofFn];rfl
    rw [he',← List.sum_toFinset e hrev]
    have hall' : l.toFinset = Finset.univ := by ext u; simp [l,hall u]
    rw [hall']
  change (∑u,e u) ≤ _
  rw [←hsum]
  exact he
end TFIMCKG
