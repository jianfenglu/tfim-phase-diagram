module

public import TFIMCKG.NewResults.Walls.Strip
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Finite axial couplings and strip energies

Enumerate each active interaction once in the positive coordinate
direction. A zero coefficient at the wrap produces a free axis.
A signed coefficient at the wrap is also allowed by the graph.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {n w h M : ℕ}

/-- An axis of size n, with the edge leaving the last site distinguished. -/
def axialCoupling (K seam : ℝ) (i : Fin n) := if i.val + 1 = n then seam else K

def seamStrength (d : Boundary) (K : ℝ) := if d = .periodic then K else 0

theorem finRotate_val_eq_mod (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  have := i.neZero
  rw [finRotate_apply,Fin.val_add]
  exact Nat.add_mod_mod _ _ _

private def axialStep (d : Boundary) (i j : Fin n) :=
  (i.val + 1 < n ∨ d = .periodic) ∧ finRotate n i = j

private theorem axialStep_iff (d : Boundary) (i j : Fin n) :
    axialStep d i j ↔ match d with
      | .free => i.val + 1 = j.val
      | .periodic => (i.val + 1) % n = j.val := by
  cases d
  · simp only [axialStep,Fin.ext_iff,finRotate_val_eq_mod]
    constructor
    · rintro ⟨hi|hi,h⟩
      · rwa [Nat.mod_eq_of_lt hi] at h
      · cases hi
    · intro he
      rw [he,Nat.mod_eq_of_lt j.isLt]
      exact ⟨Or.inl j.isLt,rfl⟩
  · simp only [axialStep,Fin.ext_iff,finRotate_val_eq_mod,or_true,true_and]

private theorem axialStep_disjoint (d : Boundary) (hd : d = .periodic → 3 ≤ n)
    (i j : Fin n) (hi : axialStep d i j) : ¬ axialStep d j i := by
  rw [axialStep_iff] at hi ⊢
  cases d
  · simp only at hi ⊢
    omega
  · have ht := hd rfl
    have he (k : Fin n) :
        (k.val + 1) % n = if k.val + 1 = n then 0 else k.val + 1 := by
      split
      · rename_i h; rw [h,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [he] at hi ⊢
    split at hi <;> split <;> omega

private theorem axialStep_or (d : Boundary) (i j : Fin n) :
    coordinateNeighbor d i j = true ↔ axialStep d i j ∨ axialStep d j i := by
  rw [axialStep_iff,axialStep_iff]
  cases d <;> simp [coordinateNeighbor]

/-- The half-weighted directed adjacency sum has exactly one term per
physical forward edge. In a free interval it also holds at sizes one and two. -/
theorem sum_coordinateNeighbor (d : Boundary) (hd : d = .periodic → 3 ≤ n)
    (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if coordinateNeighbor d i j then f i j / 2 else 0) =
      ∑ i, if i.val + 1 = n ∧ d = .free then 0 else f i (finRotate n i) := by
  classical
  let F (i j : Fin n) := if axialStep d i j then f i j / 2 else 0
  have he (i j : Fin n) : (if coordinateNeighbor d i j then f i j / 2 else 0) =
      F i j + F j i := by
    simp only [axialStep_or]
    by_cases hi : axialStep d i j
    · simp [F,hi,axialStep_disjoint d hd i j hi]
    · simp [F,hi,hs j i]
  simp only [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F j i),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∑ j, F i j) =
      if i.val + 1 < n ∨ d = .periodic then f i (finRotate n i) / 2 else 0 := by
    by_cases h : i.val + 1 < n ∨ d = .periodic
    · have hiff (j : Fin n) : axialStep d i j ↔ finRotate n i = j := and_iff_right h
      simp [F,hiff,h]
    · have hnot (j : Fin n) : ¬axialStep d i j := fun hh => h hh.1
      simp [F,hnot,h]
  rw [h]
  cases d
  · by_cases ht : i.val + 1 = n
    · simp [ht]
    · have hl : i.val + 1 < n := by omega
      simp [hl,ht]
  · simp

theorem sum_traceProduct_coordinateNeighbor (d : Boundary) (hd : d = .periodic → 3 ≤ n)
    (K : ℝ) (z : Fin n → SlabTrace M) :
    (∑ i, ∑ j, if coordinateNeighbor d i j then traceProduct K (z i) (z j) / 2 else 0) =
      ∑ i, traceProduct (axialCoupling K (seamStrength d K) i) (z i) (z (finRotate n i)) := by
  rw [sum_coordinateNeighbor d hd (fun i j => traceProduct K (z i) (z j))
    (fun _ _ => traceProduct_comm _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases d <;> by_cases hi : i.val + 1 = n <;>
    simp [axialCoupling,seamStrength,hi,traceProduct]

/-- Vertex and forward edge indices also used when either seam is signed. -/
abbrev CylinderVertex (w h : ℕ) := Fin w × Fin h

abbrev CylinderEdge (w h : ℕ) := CylinderVertex w h ⊕ CylinderVertex w h

def cylinderSrc : CylinderEdge w h → CylinderVertex w h := Sum.elim id id

def cylinderDst : CylinderEdge w h → CylinderVertex w h
  | .inl (i,j) => (finRotate w i,j)
  | .inr (i,j) => (i,finRotate h j)

def cylinderCoupling (K X Y : ℝ) : CylinderEdge w h → ℝ
  | .inl (i,_) => axialCoupling K X i
  | .inr (_,j) => axialCoupling K Y j

theorem cylinderCoupling_nonneg {K X Y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (e : CylinderEdge w h) : 0 ≤ cylinderCoupling K X Y e := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [cylinderCoupling,axialCoupling] <;> split <;> assumption

/-- Left or right column field, with intensity K per rod. -/
def stripField (K : ℝ) (right : Bool) (x : GraphFKVertex (CylinderVertex w h) M) :=
  if (if right then x.1.1.val + 1 = w else x.1.1.val = 0)
    then K / (↑(M+1 : ℕ) : ℝ) else 0

theorem stripField_nonneg {K : ℝ} (hK : 0 ≤ K) (right : Bool) :
    0 ≤ stripField (w := w) (h := h) (M := M) K right := by
  intro x
  simp only [Pi.zero_apply,stripField]
  split <;> positivity

def cylinderAction (K g X Y : ℝ) (z : CylinderVertex w h → SlabTrace M) :=
  (∑ e : CylinderEdge w h,
    traceProduct (cylinderCoupling K X Y e) (z (cylinderSrc e)) (z (cylinderDst e))) +
    ∑ i, rodTimeAction g (z i)

theorem cylinderAction_exp (K g X Y : ℝ) (z : CylinderVertex w h → SlabTrace M) :
    Real.exp (cylinderAction K g X Y z) =
      fkSpinWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K X Y) g) (Function.uncurry z) := by
  rw [fkSpinWeight,← Real.exp_sum,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := CylinderVertex w h)]
  rfl

theorem cylinderAction_split (K g X Y : ℝ) (z : CylinderVertex w h → SlabTrace M) :
    cylinderAction K g X Y z =
      ((∑ i, ∑ j, traceProduct (axialCoupling K X i) (z (i,j)) (z (finRotate w i,j))) +
       (∑ i, ∑ j, traceProduct (axialCoupling K Y j) (z (i,j)) (z (i,finRotate h j)))) +
      ∑ i, ∑ j, rodTimeAction g (z (i,j)) := by
  rw [cylinderAction,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (α₁ := Fin w) (α₂ := Fin h)]
  rfl

theorem stripAction_eq (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g a r : ℝ) (z : CylinderVertex w h → SlabTrace M) :
    stripAction d K g a r z = cylinderAction K g 0 (seamStrength d K) z +
      ((∑ i, ∑ j, if i.val = 0 then traceField K (z (i,j)) * a else 0) +
       (∑ i, ∑ j, if i.val + 1 = w then traceField K (z (i,j)) * r else 0)) := by
  have hx : (∑ i, ∑ j, ∑ k, if coordinateNeighbor .free i k then
      traceProduct K (z (i,j)) (z (k,j)) / 2 else 0) =
      ∑ i, ∑ j, traceProduct (axialCoupling K 0 i) (z (i,j)) (z (finRotate w i,j)) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      sum_traceProduct_coordinateNeighbor .free (by simp) K (fun i => z (i,j))
  have hy : (∑ i, ∑ j, ∑ l, if coordinateNeighbor d j l then
      traceProduct K (z (i,j)) (z (i,l)) / 2 else 0) =
      ∑ i, ∑ j, traceProduct (axialCoupling K (seamStrength d K) j) (z (i,j))
        (z (i,finRotate h j)) := Finset.sum_congr rfl fun i _ =>
    sum_traceProduct_coordinateNeighbor d hd K (fun j => z (i,j))
  rw [stripAction,Fintype.sum_prod_type,cylinderAction_split]
  simp only [stripSite, Finset.sum_add_distrib, hx, hy]
  ring

theorem stripAction_exp (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g a r : ℝ) (z : CylinderVertex w h → SlabTrace M) :
    Real.exp (stripAction d K g a r z) =
      disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K 0 (seamStrength d K)) g)
        (a • stripField K false + r • stripField K true) (Function.uncurry z) := by
  rw [stripAction_eq d hd,Real.exp_add,cylinderAction_exp,disorderedIsingWeight]
  congr 2
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  · by_cases hi : i.val = 0 <;> simp [stripField,hi,traceField,Finset.sum_mul,Function.uncurry]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · by_cases hi : i.val + 1 = w <;> simp [stripField,hi,traceField,Finset.sum_mul,Function.uncurry]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

theorem stripLogZ_eq_fieldLogZ (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g : ℝ) (M w : ℕ) (a r : ℝ) :
    stripLogZ d K g M w h a r =
      fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K 0 (seamStrength d K)) g)
        (a • stripField (w := w) (h := h) K false + r • stripField K true) -
      Real.log (Fintype.card (CylinderVertex w h → SlabTrace M) : ℝ) := by
  rw [stripLogZ,logMeanExp,fieldLogZ]
  congr 2
  exact Fintype.sum_equiv (Equiv.curry (CylinderVertex w h) (Fin (M+1)) Bool).symm _ _
    (stripAction_exp d hd K g a r)

end TFIMCKG
