module
public import TFIMCKG.FieldCutPlanarCracks
public import TFIMCKG.CriticalQuantumShell
/-! The infinite integer-grid Peierls labels refer to literal free-square
bonds whenever both primal endpoints are inside the finite box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def fieldBoxChart (R : ℕ) : Site (2*R+1) ↪ FieldGridPoint :=
  ⟨fun x=>((x.1.val:ℤ)-R,(x.2.val:ℤ)-R),by
    intro x y h
    apply Prod.ext <;> apply Fin.ext
    · have h := congrArg Prod.fst h
      dsimp at h
      omega
    · have h := congrArg Prod.snd h
      dsimp at h
      omega⟩

def fieldBoxInside (R : ℕ) (z : FieldGridPoint) : Prop :=
  -(R:ℤ)≤z.1 ∧ z.1≤R ∧ -(R:ℤ)≤z.2 ∧ z.2≤R

def fieldBoxInterior (R : ℕ) (z : FieldGridPoint) : Prop :=
  -(R:ℤ)<z.1 ∧ z.1<R ∧ -(R:ℤ)<z.2 ∧ z.2<R

theorem fieldBoxChart_inside (R : ℕ) (x : Site (2*R+1)) :
    fieldBoxInside R (fieldBoxChart R x) := by
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  unfold fieldBoxInside fieldBoxChart
  dsimp
  omega

def fieldBoxUnchart (R : ℕ) (z : FieldGridPoint) (h : fieldBoxInside R z) : Site (2*R+1) :=
  (⟨(z.1+R).toNat, by unfold fieldBoxInside at h; omega⟩,
    ⟨(z.2+R).toNat, by unfold fieldBoxInside at h; omega⟩)

theorem fieldBoxChart_unchart (R : ℕ) (z : FieldGridPoint) (h : fieldBoxInside R z) :
    fieldBoxChart R (fieldBoxUnchart R z h)=z := by
  unfold fieldBoxInside at h
  apply Prod.ext <;> simp only [fieldBoxChart,fieldBoxUnchart,Function.Embedding.coeFn_mk,
    Prod.fst,Prod.snd] <;> omega

theorem fieldPrimalCut_inside (R : ℕ) (e : FieldGridDualEdge)
    (h : fieldBoxInterior R (fieldPrimalSrc e) ∨ fieldBoxInterior R (fieldPrimalDst e)) :
    fieldBoxInside R (fieldPrimalSrc e) ∧ fieldBoxInside R (fieldPrimalDst e) := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp only [fieldPrimalSrc,fieldPrimalDst,fieldBoxInside,fieldBoxInterior,
    Bool.false_eq_true,ite_true,ite_false,Prod.fst,Prod.snd] at h ⊢ <;> omega

def fieldBoxDualLabel (R : ℕ) := {e : FieldGridDualEdge //
  fieldBoxInside R (fieldPrimalSrc e) ∧ fieldBoxInside R (fieldPrimalDst e)}

def fieldBoxLabelSrc {R : ℕ} (e : fieldBoxDualLabel R) : Site (2*R+1) :=
  fieldBoxUnchart R (fieldPrimalSrc e.1) e.2.1

def fieldBoxLabelDst {R : ℕ} (e : fieldBoxDualLabel R) : Site (2*R+1) :=
  fieldBoxUnchart R (fieldPrimalDst e.1) e.2.2

theorem fieldBoxLabel_adjacent {R : ℕ} (e : fieldBoxDualLabel R) :
    adjacent .free (fieldBoxLabelSrc e) (fieldBoxLabelDst e) = true := by
  let u := fieldBoxLabelSrc e
  let v := fieldBoxLabelDst e
  have hu := fieldBoxChart_unchart R (fieldPrimalSrc e.1) e.2.1
  have hv := fieldBoxChart_unchart R (fieldPrimalDst e.1) e.2.2
  change fieldBoxChart R u = _ at hu
  change fieldBoxChart R v = _ at hv
  change adjacent .free u v = true
  have hx := congrArg Prod.fst hu
  have hx' := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hu
  have hy' := congrArg Prod.snd hv
  rcases e with ⟨⟨b,x,y⟩,h⟩
  cases b <;>
    simp only [fieldBoxChart,Function.Embedding.coeFn_mk,fieldPrimalSrc,fieldPrimalDst,
      Bool.false_eq_true,ite_false,ite_true,Prod.fst,Prod.snd] at hx hx' hy hy'
  all_goals
    simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Prod.ext_iff,Fin.ext_iff]
    constructor
    · intro heq
      rw [heq] at hx hy
      omega
    · omega

def fieldBoxLabelBond {R : ℕ} (e : fieldBoxDualLabel R) : SpinSpatialBond (2*R+1) .free :=
  ⟨{fieldBoxLabelSrc e,fieldBoxLabelDst e},Finset.mem_image.mpr
    ⟨(fieldBoxLabelSrc e,fieldBoxLabelDst e),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fieldBoxLabel_adjacent e⟩,rfl⟩⟩

theorem fieldPrimal_distinct (e : FieldGridDualEdge) : fieldPrimalSrc e ≠ fieldPrimalDst e := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp [fieldPrimalSrc,fieldPrimalDst]

theorem fieldPrimal_ends_injective (e f : FieldGridDualEdge)
    (h : (fieldPrimalSrc e = fieldPrimalSrc f ∧ fieldPrimalDst e = fieldPrimalDst f) ∨
      (fieldPrimalSrc e = fieldPrimalDst f ∧ fieldPrimalDst e = fieldPrimalSrc f)) : e=f := by
  rcases e with ⟨b,x,y⟩
  rcases f with ⟨c,u,v⟩
  cases b <;> cases c <;> simp only [fieldPrimalSrc,fieldPrimalDst,ite_true,ite_false,
    Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at h ⊢ <;> omega

theorem fieldBoxLabelBond_injective (R : ℕ) : Function.Injective (@fieldBoxLabelBond R) := by
  intro e f h
  apply Subtype.ext
  apply fieldPrimal_ends_injective
  have he : ({fieldPrimalSrc e.1,fieldPrimalDst e.1} : Finset FieldGridPoint) =
      {fieldPrimalSrc f.1,fieldPrimalDst f.1} := by
    have hh := congrArg (fun t : SpinSpatialBond (2*R+1) .free => t.1.map (fieldBoxChart R)) h
    simpa [fieldBoxLabelBond,fieldBoxLabelSrc,fieldBoxLabelDst,fieldBoxChart_unchart] using hh
  have h₁ : fieldPrimalSrc e.1 ∈ ({fieldPrimalSrc f.1,fieldPrimalDst f.1}:Finset _) := by
    rw [←he]; exact Finset.mem_insert_self _ _
  have h₂ : fieldPrimalDst e.1 ∈ ({fieldPrimalSrc f.1,fieldPrimalDst f.1}:Finset _) := by
    rw [←he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
  · exact False.elim (fieldPrimal_distinct e.1 (ha.trans hb.symm))
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (fieldPrimal_distinct e.1 (ha.trans hb.symm))

end TFIMCKG
