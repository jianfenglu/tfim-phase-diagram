module
public import TFIMCKG.OrderedReferenceRationalCylinders
public import TFIMCKG.OrderedNormalizedFiniteDLR
public import TFIMCKG.OrderedRectLocalChart

/-! Exact spatial action split for an ambient graph whose edge labels
record the interior, exterior, and real crossing edges. A surrounding
physical rectangle uses its true crossing edges once and places its
fixed outer pin terms in the exterior factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators Interval

variable {A B E F H L : Type*} [Fintype E] [Fintype F] [Fintype H] [Fintype L]

def orderedPhysicalSplitSrc (s : E→A) (u : F→B) (a : H→A) : (E⊕F)⊕H→A⊕B :=
  Sum.elim (Sum.elim (Sum.inl ∘ s) (Sum.inr ∘ u)) (Sum.inl ∘ a)

def orderedPhysicalSplitDst (d : E→A) (v : F→B) (b : H→B) : (E⊕F)⊕H→A⊕B :=
  Sum.elim (Sum.elim (Sum.inl ∘ d) (Sum.inr ∘ v)) (Sum.inr ∘ b)

def orderedPhysicalExteriorAction (u v : F→B) (l : L→B) (K : ℝ)
    (p : B→ℝ→Bool) (fixed : L→ℝ→Bool) : ℝ :=
  K*((∑ j, ∫ t in (0:ℝ)..1,spin (p (u j) t)*spin (p (v j) t))+
     (∑ j, ∫ t in (0:ℝ)..1,spin (p (l j) t)*spin (fixed j t)))

/-- Completely exterior fields, including genuine fixed boundary rods
on the outer ambient box, do not enter the signed inside normalization.
Each cross edge is kept exactly once, including separate corner labels. -/
theorem orderedPhysicalSpatialAction_split
    (s d : E→A) (u v : F→B) (a : H→A) (b : H→B) (l : L→B) (K : ℝ)
    (x : A→ℝ→Bool) (y : B→ℝ→Bool) (fixed : L→ℝ→Bool) :
    orderedWorldlineSignedEnergy (orderedPhysicalSplitSrc s u a) (orderedPhysicalSplitDst d v b)
      (Sum.inr ∘ l) K (Sum.elim x y) fixed =
      orderedWorldlineSignedEnergy s d a K x (fun j=>y (b j)) +
      orderedPhysicalExteriorAction u v l K y fixed := by
  unfold orderedWorldlineSignedEnergy orderedPhysicalExteriorAction
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [orderedPhysicalSplitSrc,orderedPhysicalSplitDst,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  ring

/-- Exact positive joint Boltzmann factorization, before either
the ambient or conditional normalization is taken. -/
theorem orderedPhysicalBoltzmann_split
    (s d : E→A) (u v : F→B) (a : H→A) (b : H→B) (l : L→B) (K : ℝ)
    (x : A→ℝ→Bool) (y : B→ℝ→Bool) (fixed : L→ℝ→Bool) :
    Real.exp (orderedWorldlineSignedEnergy (orderedPhysicalSplitSrc s u a) (orderedPhysicalSplitDst d v b)
      (Sum.inr ∘ l) K (Sum.elim x y) fixed) =
      Real.exp (orderedWorldlineSignedEnergy s d a K x (fun j=>y (b j))) *
      Real.exp (orderedPhysicalExteriorAction u v l K y fixed) := by
  rw [orderedPhysicalSpatialAction_split,Real.exp_add]

/-- Exact full action in the existing literal finite lattice rectangle
chart. The chosen local rectangle uses the actual ambient mixed-edge
subtype as its collar, and all true fixed outer terms attach outside. -/
theorem orderedActualRectangleSpatialAction_split {n m : ℕ}
    (P : OrderedRectSite n m→Prop) (ell : L→OrderedRectOuter P) (K : ℝ)
    (x : OrderedRectCore P→ℝ→Bool) (y : OrderedRectOuter P→ℝ→Bool)
    (fixed : L→ℝ→Bool) :
    orderedWorldlineSignedEnergy (orderedRectBondSrc (n:=n) (h:=m)) orderedRectBondDst
      (fun j=>(ell j).val) K (Sum.elim x y ∘ (Equiv.sumCompl P).symm) fixed =
    orderedWorldlineSignedEnergy (orderedRectInnerSrc (P:=P)) orderedRectInnerDst
      (fun e=>(orderedRectMixedEndpoints e).1) K x
      (fun e=>y (orderedRectMixedEndpoints e).2) +
    orderedPhysicalExteriorAction (orderedRectOuterSrc (P:=P)) orderedRectOuterDst ell K y fixed := by
  let a := fun e : OrderedRectMixedBond P=>(orderedRectMixedEndpoints e).1
  let b := fun e : OrderedRectMixedBond P=>(orderedRectMixedEndpoints e).2
  let X := Sum.elim x y
  let V := Equiv.sumCompl P
  let J := orderedRectSplitEdgeEquiv P
  let s := orderedPhysicalSplitSrc (orderedRectInnerSrc (P:=P)) (orderedRectOuterSrc (P:=P)) a
  let d := orderedPhysicalSplitDst (orderedRectInnerDst (P:=P)) (orderedRectOuterDst (P:=P)) b
  have hE : orderedIncidenceIso V J s d orderedRectBondSrc orderedRectBondDst :=
    orderedRectSplit_incidence P
  have he :
      (∑ i : OrderedRectBond n m, ∫ t in (0:ℝ)..1,
          spin (X (V.symm (orderedRectBondSrc i)) t)*spin (X (V.symm (orderedRectBondDst i)) t)) =
        ∑ i : (OrderedRectInsideBond P⊕OrderedRectOutsideBond P)⊕OrderedRectMixedBond P,
          ∫ t in (0:ℝ)..1,spin (X (s i) t)*spin (X (d i) t) := by
    symm
    apply Fintype.sum_equiv J
    intro i
    rcases hE i with ⟨hs,hd⟩|⟨hs,hd⟩
    · rw [←hs,←hd,V.symm_apply_apply,V.symm_apply_apply]
    · rw [←hs,←hd,V.symm_apply_apply,V.symm_apply_apply]
      congr 1
      funext t
      exact mul_comm _ _
  have hL (j : L) : (V.symm (ell j).val) = .inr (ell j) :=
    V.symm_apply_apply (.inr (ell j))
  have hOut :
      (∑ j : L,∫ t in (0:ℝ)..1,spin (X (V.symm (ell j).val) t)*spin (fixed j t))=
      ∑ j : L,∫ t in (0:ℝ)..1,spin (X (.inr (ell j)) t)*spin (fixed j t) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hL j]
  calc
    _ = orderedWorldlineSignedEnergy s d (Sum.inr ∘ ell) K X fixed := by
      unfold orderedWorldlineSignedEnergy
      simp only [Function.comp_apply]
      rw [he,hOut]
    _ = _ := orderedPhysicalSpatialAction_split _ _ _ _ a b ell K x y fixed


end TFIMCKG
