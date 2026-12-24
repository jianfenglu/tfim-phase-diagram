module
public import TFIMCKG.OrderedFKLocalGeometryStep
public import TFIMCKG.OrderedFKLocalRelabel
public import TFIMCKG.OrderedCollaredStripComparison
public import TFIMCKG.OrderedDomainWireAverage

/-! Put the exact translated mesh rectangle first in the ambient
edge enumeration, retaining every original exterior edge. The
conditional event continues to read only the complementary bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X E F : Type*} [Fintype E] [Fintype F]

def orderedFKCompareExterior (e : E ↪ F) := {i : F // i∉Set.range e}

noncomputable instance orderedFKCompareExterior_fintype (e : E ↪ F) :
    Fintype (orderedFKCompareExterior e) := by
  unfold orderedFKCompareExterior
  infer_instance

def orderedFKCompareSplit (e : E ↪ F) : E⊕orderedFKCompareExterior e ≃ F :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

@[simp] theorem orderedFKCompareSplit_left (e : E ↪ F) (a : E) :
    orderedFKCompareSplit e (.inl a)=e a := rfl

@[simp] theorem orderedFKCompareSplit_right (e : E ↪ F) (a : orderedFKCompareExterior e) :
    orderedFKCompareSplit e (.inr a)=a.val := rfl

def orderedFKCompareFill (e : E ↪ F) (a : E→Bool) (b : orderedFKCompareExterior e→Bool) :
    F→Bool := Sum.elim a b ∘ (orderedFKCompareSplit e).symm

theorem orderedFKCompareFill_left (e : E ↪ F) (a : E→Bool) (b : orderedFKCompareExterior e→Bool) (x : E) :
    orderedFKCompareFill e a b (e x)=a x := by
  change Sum.elim a b ((orderedFKCompareSplit e).symm (orderedFKCompareSplit e (.inl x)))=a x
  rw [Equiv.symm_apply_apply]
  rfl

theorem orderedFKCompareFill_right (e : E ↪ F) (a : E→Bool) (b : orderedFKCompareExterior e→Bool)
    (x : orderedFKCompareExterior e) : orderedFKCompareFill e a b x.val=b x := by
  change Sum.elim a b ((orderedFKCompareSplit e).symm (orderedFKCompareSplit e (.inr x)))=b x
  rw [Equiv.symm_apply_apply]
  rfl

theorem orderedFKCompare_exterior_reads (e : E ↪ F) (P : (F→Bool)→Prop)
    (hP : OrderedFKReadsOn (Set.range e)ᶜ P) (a : E→Bool) (b : orderedFKCompareExterior e→Bool) :
    P (orderedFKCompareFill e a b) ↔ P (orderedFKCompareFill e (fun _=>false) b) := by
  apply hP
  intro x hx
  exact (orderedFKCompareFill_right e a b ⟨x,hx⟩).trans
    (orderedFKCompareFill_right e (fun _=>false) b ⟨x,hx⟩).symm

theorem orderedFKCompare_actual_rectangle_incidence
    {n h N H x y : ℕ} (M : ℕ) (hx : x+n≤N) (hy : y+h≤H)
    (K g : ℝ) :
    let v := orderedRectTranslateMeshSites M hx hy
    let edge := orderedRectTranslateMeshBonds M hx hy
    let f := orderedFKCompareSplit edge
    (∀ a,graphFKSrc orderedRectBondSrc (f (.inl a))=v (graphFKSrc orderedRectBondSrc a)) ∧
    (∀ a,graphFKDst orderedRectBondDst (f (.inl a))=v (graphFKDst orderedRectBondDst a)) ∧
    (∀ a,graphFKCoupling (V:=OrderedRectSite N H) M
        (fun _ : OrderedRectBond N H=>K) g (f (.inl a)) =
      graphFKCoupling (V:=OrderedRectSite n h) M (fun _ : OrderedRectBond n h=>K) g a) := by
  intro v edge f
  refine ⟨?_,?_,?_⟩
  · intro a
    exact (orderedRectTranslateMesh_incidence M hx hy a).1.symm
  · intro a
    exact (orderedRectTranslateMesh_incidence M hx hy a).2.symm
  · rintro (a|a) <;> rfl

end TFIMCKG
