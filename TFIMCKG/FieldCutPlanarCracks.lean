module
public import TFIMCKG.CriticalSimonParity
/-! Integer-coordinate dual edges of the square lattice. The boundary of a
finite set of primal sites has even degree at every dual vertex. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev FieldGridPoint := ℤ × ℤ
abbrev FieldGridDualEdge := Bool × FieldGridPoint

def fieldDualSrc (e : FieldGridDualEdge) : FieldGridPoint := e.2

def fieldDualDst (e : FieldGridDualEdge) : FieldGridPoint :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

def fieldPrimalSrc (e : FieldGridDualEdge) : FieldGridPoint :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

def fieldPrimalDst (e : FieldGridDualEdge) : FieldGridPoint :=
  (e.2.1+1,e.2.2+1)

def fieldPrimalIncident (z : FieldGridPoint) : Finset FieldGridDualEdge :=
  {(true,(z.1,z.2-1)),(true,(z.1-1,z.2-1)),(false,(z.1-1,z.2)),(false,(z.1-1,z.2-1))}

def fieldDualIncident (z : FieldGridPoint) : Finset FieldGridDualEdge :=
  {(true,z),(true,(z.1,z.2-1)),(false,z),(false,(z.1-1,z.2))}

theorem fieldPrimalIncident_iff (z : FieldGridPoint) (e : FieldGridDualEdge) :
    e ∈ fieldPrimalIncident z ↔ fieldPrimalSrc e=z ∨ fieldPrimalDst e=z := by
  rcases z with ⟨x,y⟩
  rcases e with ⟨b,u,v⟩
  cases b <;>
    simp only [fieldPrimalIncident,fieldPrimalSrc,fieldPrimalDst,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true,false_and,true_and,false_or,or_false] <;> omega

theorem fieldDualIncident_iff (z : FieldGridPoint) (e : FieldGridDualEdge) :
    e ∈ fieldDualIncident z ↔ fieldDualSrc e=z ∨ fieldDualDst e=z := by
  rcases z with ⟨x,y⟩
  rcases e with ⟨b,u,v⟩
  cases b <;>
    simp only [fieldDualIncident,fieldDualSrc,fieldDualDst,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true,false_and,true_and,false_or,or_false] <;> omega

theorem fieldDualEndpoints_ne (e : FieldGridDualEdge) : fieldDualSrc e ≠ fieldDualDst e := by
  rcases e with ⟨b,u,v⟩
  cases b <;> simp [fieldDualSrc,fieldDualDst]

def fieldGridMark (P : Finset FieldGridPoint) (v : FieldGridPoint) : SimonBit :=
  if v∈P then 1 else 0

def fieldGridCrack (P : Finset FieldGridPoint) (e : FieldGridDualEdge) : SimonBit :=
  fieldGridMark P (fieldPrimalSrc e) + fieldGridMark P (fieldPrimalDst e)

def fieldDualBoundary (P : Finset FieldGridPoint) : Finset FieldGridDualEdge :=
  (P.biUnion fieldPrimalIncident).filter (fun e => fieldGridCrack P e = 1)

theorem fieldDualBoundary_mem (P : Finset FieldGridPoint) (e : FieldGridDualEdge) :
    e ∈ fieldDualBoundary P ↔ fieldGridCrack P e = 1 := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    by_cases hs : fieldPrimalSrc e∈P
    · exact Finset.mem_biUnion.mpr ⟨_,hs,(fieldPrimalIncident_iff _ _).mpr (Or.inl rfl)⟩
    · by_cases hd : fieldPrimalDst e∈P
      · exact Finset.mem_biUnion.mpr ⟨_,hd,(fieldPrimalIncident_iff _ _).mpr (Or.inr rfl)⟩
      · exfalso
        simp [fieldGridCrack,fieldGridMark,hs,hd,zero_ne_one] at h

theorem fieldDualBoundary_primal_cut (P : Finset FieldGridPoint) (e : FieldGridDualEdge)
    (he : e∈fieldDualBoundary P) :
    (fieldPrimalSrc e∈P ∧ fieldPrimalDst e∉P) ∨
      (fieldPrimalSrc e∉P ∧ fieldPrimalDst e∈P) := by
  have hc := (fieldDualBoundary_mem P e).mp he
  unfold fieldGridCrack fieldGridMark at hc
  by_cases hs : fieldPrimalSrc e∈P <;> by_cases hd : fieldPrimalDst e∈P
  · simp [hs,hd,simonBit_add_self,zero_ne_one] at hc
  · exact Or.inl ⟨hs,hd⟩
  · exact Or.inr ⟨hs,hd⟩
  · simp [hs,hd,zero_ne_one] at hc

theorem fieldDualBoundary_even (P : Finset FieldGridPoint) (z : FieldGridPoint) :
    (∑ e ∈ fieldDualBoundary P, simonPair (fieldDualSrc e) (fieldDualDst e) z) = 0 := by
  let B := fieldDualBoundary P
  let I := fieldDualIncident z
  have hpair (e : FieldGridDualEdge) :
      simonPair (fieldDualSrc e) (fieldDualDst e) z = if e∈I then 1 else 0 := by
    by_cases h : e∈I
    · rw [ite_eq_left h]
      rcases (fieldDualIncident_iff z e).mp h with hs|hd
      · have hne : fieldDualDst e ≠ z := fun h => fieldDualEndpoints_ne e (hs.trans h.symm)
        simp [simonPair,simonDelta,hs,hne]
      · have hne : fieldDualSrc e ≠ z := fun h => fieldDualEndpoints_ne e (h.trans hd.symm)
        simp [simonPair,simonDelta,hd,hne]
    · rw [ite_eq_right h]
      have hs : fieldDualSrc e ≠ z := fun hs => h ((fieldDualIncident_iff z e).mpr (Or.inl hs))
      have hd : fieldDualDst e ≠ z := fun hd => h ((fieldDualIncident_iff z e).mpr (Or.inr hd))
      simp [simonPair,simonDelta,hs,hd]
  have hI : (∑ e ∈ I, fieldGridCrack P e) = 0 := by
    rcases z with ⟨x,y⟩
    unfold I fieldDualIncident
    rw [Finset.sum_insert (by simp <;> omega),Finset.sum_insert (by simp),Finset.sum_insert (by simp <;> omega),
      Finset.sum_singleton]
    simp only [fieldGridCrack,fieldPrimalSrc,fieldPrimalDst,ite_true]
    simp only [sub_add_cancel]
    let a := fieldGridMark P (x,y)
    let b := fieldGridMark P (x+1,y)
    let c := fieldGridMark P (x,y+1)
    let d := fieldGridMark P (x+1,y+1)
    change (c+d)+((a+b)+((b+d)+(a+c))) = 0
    calc
      _ = ((a+a)+(b+b))+((c+c)+(d+d)) := by ac_rfl
      _ = _ := by simp only [simonBit_add_self,zero_add]
  have hB (e : FieldGridDualEdge) : fieldGridCrack P e = if e∈B then 1 else 0 := by
    rcases simonBit_eq_zero_or_one (fieldGridCrack P e) with hs|hs
    · have h : e∉B := fun hb => zero_ne_one (hs.symm.trans ((fieldDualBoundary_mem P e).mp hb))
      simp [h,hs]
    · have h : e∈B := (fieldDualBoundary_mem P e).mpr hs
      simp [h,hs]
  change (∑ e ∈ B, simonPair (fieldDualSrc e) (fieldDualDst e) z) = 0
  simp_rw [hpair]
  rw [← Finset.sum_filter]
  have he : B.filter (fun e => e∈I) = I.filter (fun e => e∈B) := by
    ext e
    simp [and_comm]
  rw [he,Finset.sum_filter]
  simpa only [hB] using hI

/-- A finite true region containing the origin has odd crack intersections
with the nonnegative horizontal-axis ray. -/
theorem fieldDualBoundary_positive_ray {P : Finset FieldGridPoint} (h0 : ((0,0):FieldGridPoint)∈P)
    (N : ℕ) (hN : ((N:ℤ),0)∉P) :
    (∑ i ∈ Finset.range N, fieldGridCrack P (true,((i:ℤ),-1))) = 1 := by
  have ht (n : ℕ) : (∑ i ∈ Finset.range n, fieldGridCrack P (true,((i:ℤ),-1))) =
      fieldGridMark P (0,0) + fieldGridMark P ((n:ℤ),0) := by
    induction n with
    | zero => simp [simonBit_add_self]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [fieldGridCrack,fieldPrimalSrc,fieldPrimalDst,ite_true,neg_add_cancel,
        Nat.cast_add,Nat.cast_one]
      rw [add_assoc,← add_assoc (fieldGridMark P ((n:ℤ),0)),simonBit_add_self,zero_add]
  rw [ht]
  simp [fieldGridMark,h0,hN]

end TFIMCKG
