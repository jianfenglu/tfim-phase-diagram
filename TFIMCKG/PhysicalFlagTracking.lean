module
public import TFIMCKG.PhysicalFlagDilation
public import TFIMCKG.PhysicalCellColor

/-! # Local flag tracking in CKG sweep propagation
A truncated word has all untracked flags at zero. On such a vector the global
vacuum reflection agrees exactly with its restriction to the tracked flags.
Dilation does not destroy disjoint physical gate commutation.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

def cellFlagsSupported (s : Finset I) (v : CellFlagHilbert I L) : Prop :=
  ∀ (t : SpinConfig I) (i : I), i ∉ s → t i = true → v t=0

omit [DecidableEq I] in
theorem flagsSupported_vacuum (s : Finset I) (v : TFIMCellHilbert L) :
    cellFlagsSupported s (cellFlagVacuum v) := by
  intro t i _ ht
  have h : t ≠ (fun _ => false) := fun e => by have e' := congrFun e i; simp [ht] at e'
  simp [cellFlagVacuum,h]

theorem flagsSupported_gate (s : Finset I) {v : CellFlagHilbert I L} (hv : cellFlagsSupported s v)
    (i : I) (q : TFIMCellOp L) : cellFlagsSupported (insert i s) (cellFlagGate i q v) := by
  intro t j hj ht; simp only [Finset.mem_insert,not_or] at hj
  rw [cellFlagGate_apply,hv t j hj.2 ht,hv (flip i t) j hj.2 (by simpa [flip_apply_ne hj.1] using ht)]
  simp

def cellFlagReflect (s : Finset I) : CellFlagOp I L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun t : SpinConfig I => if ∀ i ∈ s, t i = false then v t else -(v t))
      map_add' := by intro a b; ext1 t; simp only [WithLp.ofLp_add,Pi.add_apply]; split_ifs <;> abel
      map_smul' := by intro c a; ext1 t; simp only [WithLp.ofLp_smul,Pi.smul_apply]; split_ifs <;> simp }

theorem cellFlagReflect_apply (s : Finset I) (v : CellFlagHilbert I L) (t) :
    cellFlagReflect s v t = if ∀ i∈s, t i=false then v t else -(v t) := rfl

theorem flagsSupported_reflect (s t : Finset I) {v : CellFlagHilbert I L} (hv : cellFlagsSupported s v) :
    cellFlagsSupported s (cellFlagReflect t v) := by
  intro τ i h ht; rw [cellFlagReflect_apply,hv τ i h ht]; simp

/-- No error is incurred by dropping untracked flags from the vacuum reflection. -/
theorem cellFlagReflect_eq_on_tracked (s : Finset I) (v : CellFlagHilbert I L)
    (hv : cellFlagsSupported s v) : cellFlagReflect Finset.univ v = cellFlagReflect s v := by
  ext1 t
  change (if ∀ i∈(Finset.univ : Finset I), t i=false then v t else -(v t)) =
    if ∀ i∈s, t i=false then v t else -(v t)
  by_cases h : ∀ i∈s, t i=false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; split_ifs with ha
    · rfl
    · push Not at ha
      obtain ⟨i,_,hi⟩ := ha
      have hh := hv t i (fun hz => hi (h i hz)) (by cases ht:t i <;> simp_all)
      simp [hh]
  · have h' : ¬∀ i∈(Finset.univ : Finset I), t i=false := fun hall => h (fun i _ => hall i (Finset.mem_univ _))
    simp only [ite_eq_right_of_eq_false _ _ (eq_false h),ite_eq_right_of_eq_false _ _ (eq_false h')]

theorem cellFlagReflect_fix_vacuum (s : Finset I) (v : TFIMCellHilbert L) :
    cellFlagReflect s (cellFlagVacuum v) = cellFlagVacuum v := by
  ext1 t
  change (if ∀ i∈s, t i=false then cellFlagVacuum v t else -(cellFlagVacuum v t)) = _
  by_cases h : t=(fun _ : I => false)
  · subst t; simp
  · simp [cellFlagVacuum,h]

theorem cellFlagReflect_gate_commute (s : Finset I) (i : I) (hi : i∉s) (q : TFIMCellOp L) :
    Commute (cellFlagReflect s) (cellFlagGate i q) := by
  apply ContinuousLinearMap.ext; intro v; ext1 t
  change (cellFlagReflect s (cellFlagGate i q v)) t = (cellFlagGate i q (cellFlagReflect s v)) t
  simp only [cellFlagReflect_apply,cellFlagGate_apply]
  have he : (∀ j∈s, flip i t j=false) ↔ (∀ j∈s, t j=false) := by
    constructor <;> intro h j hj
    · simpa [flip_apply_ne (show j≠i from fun e => hi (e ▸ hj))] using h j hj
    · simpa [flip_apply_ne (show j≠i from fun e => hi (e ▸ hj))] using h j hj
  split_ifs <;> simp only [map_neg,neg_neg,neg_add_rev] <;>
    first | (exfalso; tauto) | abel

omit [Fintype I] in
private lemma flag_flip_comm (i j : I) (h : i≠j) (t : SpinConfig I) :
    flip i (flip j t)=flip j (flip i t) := by
  funext k
  by_cases hi : k=i
  · subst k; simp [flip_apply_ne h]
  · by_cases hj : k=j
    · subst k; simp [flip_apply_ne hi]
    · simp [flip_apply_ne hi,flip_apply_ne hj]

/-- A commuting pair of physical gates lifts to commuting dilation unitaries
when they own different flags. No support claim is inferred from commutation
of the compressions alone: all cross-block CFC commutators are checked. -/
theorem cellFlagGate_commute {i j : I} (hd : i≠j) {q p : TFIMCellOp L} (h : Commute q p) :
    Commute (cellFlagGate i q) (cellFlagGate j p) := by
  let R := flagCofactor q
  let S := flagCofactor p
  have h1 (v) : q (p v)=p (q v) := DFunLike.congr_fun h.eq v
  have h2 (v) : q (S v)=S (q v) := DFunLike.congr_fun (flagCofactor_commute h.symm).symm.eq v
  have h3 (v) : R (p v)=p (R v) := DFunLike.congr_fun (flagCofactor_commute h).eq v
  have h4 (v) : R (S v)=S (R v) := DFunLike.congr_fun (flagCofactor_commute (flagCofactor_commute h.symm).symm).eq v
  apply ContinuousLinearMap.ext; intro v; ext1 t
  change (cellFlagGate i q (cellFlagGate j p v)) t = (cellFlagGate j p (cellFlagGate i q v)) t
  simp only [cellFlagGate_apply,flip_apply_ne hd,flip_apply_ne hd.symm,flag_flip_comm i j hd]
  change (if t i then -(q ((if t j then -(p (v t)) else p (v t))+S (v (flip j t)))) else
    q ((if t j then -(p (v t)) else p (v t))+S (v (flip j t))))+
    R ((if t j then -(p (v (flip i t))) else p (v (flip i t)))+S (v (flip j (flip i t)))) =
    (if t j then -(p ((if t i then -(q (v t)) else q (v t))+R (v (flip i t)))) else
    p ((if t i then -(q (v t)) else q (v t))+R (v (flip i t))))+
    S ((if t i then -(q (v (flip j t))) else q (v (flip j t)))+R (v (flip j (flip i t))))
  cases t i <;> cases t j <;> simp [map_add,map_neg,h1,h2,h3,h4] <;> abel

end TFIMCKG
