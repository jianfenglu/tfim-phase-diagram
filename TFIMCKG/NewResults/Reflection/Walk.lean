module

public import TFIMCKG.NewResults.Skeleton.Span
public import TFIMCKG.NewResults.Load.Visitors
public import TFIMCKG.NewResults.Reflection.Intersection

/-!
# Signed steps in both coordinates of a projected walk

Appendix J.3.2, L4986–4996. Each step uses the projection of an actual
occupied bond. A walk can switch time at a common rod. The two integer
indices count signed lattice steps before division by the periods.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {P Q : CylinderShape w h M}

def usesRowBond (P : CylinderShape w h M) (x : CylinderVertex w h) : Prop :=
  ∃ t, P (.inl (.inl x,t)) = true

def usesColumnBond (P : CylinderShape w h M) (x : CylinderVertex w h) : Prop :=
  ∃ t, P (.inl (.inr x,t)) = true

inductive TraceWalk (P : CylinderShape w h M) :
    CylinderVertex w h → CylinderVertex w h → ℤ → ℤ → Prop
  | east (x) (he : usesRowBond P x) : TraceWalk P x ((rectangle w h).X x) 1 0
  | north (x) (he : usesColumnBond P x) : TraceWalk P x ((rectangle w h).Y x) 0 1
  | nil (x) : TraceWalk P x x 0 0
  | rev {x y a b} (p : TraceWalk P x y a b) : TraceWalk P y x (-a) (-b)
  | append {x y z a b c d} (p : TraceWalk P x y a b) (q : TraceWalk P y z c d) :
    TraceWalk P x z (a+c) (b+d)

variable {x y : CylinderVertex w h} {a b : ℤ}

def traceDisplacement (P : CylinderShape w h M) (a b : ℤ) : Prop :=
  ∃ x, TraceWalk P x x a b

def traceContact (P Q : CylinderShape w h M) : Prop :=
  ∃ x, visitsRod x P ∧ visitsRod x Q

def FullTraceRank (P : CylinderShape w h M) : Prop :=
  ∃ a b c d, traceDisplacement P a b ∧ traceDisplacement P c d ∧ a*d ≠ b*c

theorem usesRowBond.visits (he : usesRowBond P x) :
    visitsRod x P ∧ visitsRod ((rectangle w h).X x) P := by
  obtain ⟨t,ht⟩ := he
  exact ⟨⟨t,_,ht,.inl rfl⟩,⟨t,_,ht,.inr rfl⟩⟩

theorem usesColumnBond.visits (he : usesColumnBond P x) :
    visitsRod x P ∧ visitsRod ((rectangle w h).Y x) P := by
  obtain ⟨t,ht⟩ := he
  exact ⟨⟨t,_,ht,.inl rfl⟩,⟨t,_,ht,.inr rfl⟩⟩

theorem TraceWalk.projected (p : TraceWalk P x y a b) : ProjectedWalk P x y a := by
  induction p with
  | east x he | north x he =>
    obtain ⟨t,ht⟩ := he
    exact ProjectedWalk.bond _ ht
  | nil => exact .nil _
  | rev _ ih => exact ih.rev
  | append _ _ ih ij => exact ih.append ij

theorem ProjectedWalk.trace (p : ProjectedWalk P x y a) : ∃ b, TraceWalk P x y a b := by
  induction p with
  | bond e he =>
    rcases e with ⟨u | v,t⟩ | v
    · exact ⟨0,.east u ⟨t,he⟩⟩
    · exact ⟨1,.north v ⟨t,he⟩⟩
    · exact ⟨0,.nil _⟩
  | nil => exact ⟨0,.nil _⟩
  | rev _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,p.rev⟩
  | append _ _ ih ij =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := ij
    exact ⟨_,p.append q⟩

theorem TraceWalk.mono (p : TraceWalk P x y a b) (hPQ : P ≤ Q) : TraceWalk Q x y a b := by
  induction p with
  | east x he =>
    obtain ⟨t,ht⟩ := he
    exact .east x ⟨t,Bool.le_iff_imp.mp (hPQ _) ht⟩
  | north x he =>
    obtain ⟨t,ht⟩ := he
    exact .north x ⟨t,Bool.le_iff_imp.mp (hPQ _) ht⟩
  | nil => exact .nil _
  | rev _ ih => exact ih.rev
  | append _ _ ih ij => exact ih.append ij

theorem traceDisplacement.mono (p : traceDisplacement P a b) (hPQ : P ≤ Q) :
    traceDisplacement Q a b := by
  obtain ⟨x,hx⟩ := p
  exact ⟨x,hx.mono hPQ⟩

theorem TraceWalk.vertical [NeZero h] (p : TraceWalk P x y a b) :
    y.2 = x.2 + b • (1 : Fin h) := by
  induction p with
  | east x he => change x.2 = x.2 + (0:ℤ) • (1 : Fin h); simp
  | north x he =>
    change finRotate h x.2 = x.2 + (1:ℤ) • (1 : Fin h)
    rw [one_smul,finRotate_apply]
  | nil => simp
  | rev _ ih => rw [ih,neg_smul,add_neg_cancel_right]
  | append _ _ ih ij => rw [ij,ih,add_smul,add_assoc]

def traceHub (P Q : CylinderShape w h M) : Prop :=
  traceContact P Q ∧ FullTraceRank (P ⊔ Q)

theorem traceContact.symm (h : traceContact P Q) : traceContact Q P := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨x,hy,hx⟩

theorem traceHub.symm (ht : traceHub P Q) : traceHub Q P := by
  exact ⟨ht.1.symm,sup_comm P Q ▸ ht.2⟩

end TFIMCKG
