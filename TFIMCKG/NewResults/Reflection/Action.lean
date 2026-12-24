module

public import TFIMCKG.NewResults.Reflection.Isometry
public import TFIMCKG.NewResults.Reflection.Walk

/-!
# Width isometries of projected walks and hub pairs

Appendix J.3.2, p. 123, L4986–4990. Reflection reverses east steps and
preserves north steps, so the determinant of two displacements only changes
sign. Applying the inverse isometry exchanges the fixed and moving families
without changing either the contact test or the rank-two hub test.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid

variable {w h M : ℕ}

/-- Invert a width isometry. Reflections are self-inverse, and translations
are inverted by negating their offsets. -/
def inverseShift : Equiv.Perm (Bool × Fin w) :=
  Function.Involutive.toPerm (fun z => (z.1, if z.1 then z.2 else -z.2)) (by
    rintro ⟨b,t⟩
    cases b <;> simp)

@[simp] theorem inverseShift_symm : (inverseShift (w := w)).symm = inverseShift := rfl

variable (z : Bool × Fin w)

theorem inverseShift_apply : inverseShift z = (z.1, if z.1 then z.2 else -z.2) := rfl

@[simp] theorem inverseShift_fst : (inverseShift z).1 = z.1 := rfl

@[simp] theorem inverseShift_inverseShift : inverseShift (inverseShift z) = z :=
  (inverseShift (w := w)).symm_apply_apply z

variable [NeZero w]

@[simp] theorem shiftRod_inverseShift_shiftRod (x : CylinderVertex w h) :
    shiftRod (inverseShift z) (shiftRod z x) = x := by
  cases hz : z.1 <;> simp [inverseShift_apply, shiftRod_apply, hz]

@[simp] theorem shiftMeshEdge_inverseShift_shiftMeshEdge
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    shiftMeshEdge (inverseShift z) h M (shiftMeshEdge z h M e) = e := by
  rcases e with ⟨⟨i,j⟩ | x,t⟩ | ⟨x,t⟩
  · cases hz : z.1 <;> simp [inverseShift_apply, shiftRod_apply, hz]
    abel
  · simp
  · simp

@[simp] theorem shiftShape_inverseShift_shiftShape (P : CylinderShape w h M) :
    shiftShape (inverseShift z) h M (shiftShape z h M P) = P := by
  funext e
  have he := shiftShape_shiftMeshEdge (inverseShift z) (shiftShape z h M P) (shiftMeshEdge z h M e)
  rwa [shiftMeshEdge_inverseShift_shiftMeshEdge, shiftShape_shiftMeshEdge] at he

@[simp] theorem shiftShape_shiftShape_inverseShift (P : CylinderShape w h M) :
    shiftShape z h M (shiftShape (inverseShift z) h M P) = P := by
  simpa only [inverseShift_inverseShift] using shiftShape_inverseShift_shiftShape (inverseShift z) P

variable {P Q : CylinderShape w h M} {x y : CylinderVertex w h} {a b : ℤ}

theorem usesRowBond.shift (he : usesRowBond P x) :
    usesRowBond (shiftShape z h M P)
      (shiftRod z (if z.1 then (rectangle w h).X x else x)) := by
  obtain ⟨t,ht⟩ := he
  have hp := (shiftShape_shiftMeshEdge z P (.inl (.inl x,t))).trans ht
  rw [shiftMeshEdge_horizontal] at hp
  exact ⟨t,hp⟩

theorem usesColumnBond.shift (he : usesColumnBond P x) :
    usesColumnBond (shiftShape z h M P) (shiftRod z x) := by
  obtain ⟨t,ht⟩ := he
  exact ⟨t,(shiftShape_shiftMeshEdge z P (.inl (.inr x,t))).trans ht⟩

private theorem shiftRod_X_of_false (hz : z.1 = false) (x : CylinderVertex w h) :
    shiftRod z ((rectangle w h).X x) = (rectangle w h).X (shiftRod z x) := by
  rcases x with ⟨i,j⟩
  simp [shiftRod_apply, hz, add_right_comm]

private theorem X_shiftRod_X_of_true (hz : z.1 = true) (x : CylinderVertex w h) :
    (rectangle w h).X (shiftRod z ((rectangle w h).X x)) = shiftRod z x := by
  rcases x with ⟨i,j⟩
  simp [shiftRod_apply, hz]
  abel

private theorem shiftRod_Y (x : CylinderVertex w h) :
    shiftRod z ((rectangle w h).Y x) = (rectangle w h).Y (shiftRod z x) := by
  rcases x with ⟨i,j⟩
  simp [shiftRod_apply]

/-- Reflection negates the horizontal step count and preserves the vertical one. -/
theorem TraceWalk.shift (p : TraceWalk P x y a b) :
    TraceWalk (shiftShape z h M P) (shiftRod z x) (shiftRod z y)
      (if z.1 then -a else a) b := by
  induction p with
  | east x he =>
    have hp := TraceWalk.east _ (he.shift z)
    cases hz : z.1
    · simpa only [hz, Bool.false_eq_true, ↓reduceIte, shiftRod_X_of_false z hz] using hp
    · simpa only [hz, ↓reduceIte, X_shiftRod_X_of_true z hz, neg_zero] using hp.rev
  | north x he =>
    rw [shiftRod_Y, neg_zero, ite_self]
    exact .north _ (he.shift z)
  | nil x =>
    rw [neg_zero, ite_self]
    exact .nil _
  | rev _ ih =>
    cases hz : z.1 <;> simpa only [hz, Bool.false_eq_true, ↓reduceIte] using ih.rev
  | append _ _ ih ij =>
    cases hz : z.1 <;> simpa only [hz, Bool.false_eq_true, ↓reduceIte, neg_add] using ih.append ij

theorem traceDisplacement.shift (p : traceDisplacement P a b) :
    traceDisplacement (shiftShape z h M P) (if z.1 then -a else a) b := by
  obtain ⟨x,hx⟩ := p
  exact ⟨_,hx.shift z⟩

theorem FullTraceRank.shift (hp : FullTraceRank P) : FullTraceRank (shiftShape z h M P) := by
  obtain ⟨a,b,c,d,p,q,hdet⟩ := hp
  refine ⟨_,_,_,_,p.shift z,q.shift z,?_⟩
  cases hz : z.1 <;> simpa [neg_mul, mul_neg] using hdet

theorem traceContact.shift (hp : traceContact P Q) :
    traceContact (shiftShape z h M P) (shiftShape z h M Q) := by
  obtain ⟨x,hx,hy⟩ := hp
  exact ⟨shiftRod z x,(visitsRod_shiftShape z x P).mpr hx,(visitsRod_shiftShape z x Q).mpr hy⟩

theorem shiftShape_sup (P Q : CylinderShape w h M) :
    shiftShape z h M (P ⊔ Q) = shiftShape z h M P ⊔ shiftShape z h M Q := rfl

theorem traceHub.shift (hp : traceHub P Q) :
    traceHub (shiftShape z h M P) (shiftShape z h M Q) :=
  ⟨hp.1.shift z,hp.2.shift z⟩

/-- View a moving component as the anchor by inverting the shift. -/
theorem traceContact_shiftShape_right_iff (P Q : CylinderShape w h M) :
    traceContact P (shiftShape z h M Q) ↔ traceContact Q (shiftShape (inverseShift z) h M P) := by
  constructor
  · intro hp
    simpa only [shiftShape_inverseShift_shiftShape] using hp.symm.shift (inverseShift z)
  · intro hp
    simpa only [shiftShape_shiftShape_inverseShift] using hp.symm.shift z

/-- The same exchange of the two families preserves the rank-two condition. -/
theorem traceHub_shiftShape_right_iff (P Q : CylinderShape w h M) :
    traceHub P (shiftShape z h M Q) ↔ traceHub Q (shiftShape (inverseShift z) h M P) := by
  constructor
  · intro hp
    simpa only [shiftShape_inverseShift_shiftShape] using hp.symm.shift (inverseShift z)
  · intro hp
    simpa only [shiftShape_shiftShape_inverseShift] using hp.symm.shift z

end TFIMCKG
