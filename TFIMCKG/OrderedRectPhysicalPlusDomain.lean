module
public import TFIMCKG.OrderedRectangle

/-! Literal spatial interpretation of the hard-pin rectangle: dynamic
sites (0,…,n)×(1,…,h), pinned upper/lower neighbors and lateral neighbors.
There are no missing crossing edges or corner fields. At h=0 all
vertices are pinned and the pin-only bonds contribute a harmless scalar. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedRectPlusDomain (n h : ℕ) : Set (ℤ×ℤ) :=
  {x | 0≤x.1 ∧ x.1≤n ∧ 1≤x.2 ∧ x.2≤h}

def orderedRectPinPhysicalSite (n h : ℕ) : RectPinVertex n h→ℤ×ℤ
  | .inl (x,y) => (x.val,y.val)
  | .inr (b,j) => (if b then (n:ℤ)+1 else -1,(j.val:ℤ)+1)

def orderedRectPhysicalNeighbor (x y : ℤ×ℤ) : Prop :=
  (x.1=y.1 ∧ x.2+1=y.2) ∨ (x.1=y.1 ∧ y.2+1=x.2) ∨
  (x.2=y.2 ∧ x.1+1=y.1) ∨ (x.2=y.2 ∧ y.1+1=x.1)

theorem orderedRectPinPhysicalSite_injective (n h : ℕ) :
    Function.Injective (orderedRectPinPhysicalSite n h) := by
  rintro (⟨i,j⟩|⟨b,k⟩) (⟨x,y⟩|⟨b',k'⟩) H
  · apply congrArg Sum.inl
    apply Prod.ext <;> apply Fin.ext
    · have he := congrArg Prod.fst H
      change (i.val:ℤ)=x.val at he
      exact_mod_cast he
    · have he := congrArg Prod.snd H
      change (j.val:ℤ)=y.val at he
      exact_mod_cast he
  · have hx := congrArg Prod.fst H
    have hi := i.isLt
    cases b' <;> simp [orderedRectPinPhysicalSite] at hx <;> omega
  · have hx := congrArg Prod.fst H
    have hi := x.isLt
    cases b <;> simp [orderedRectPinPhysicalSite] at hx <;> omega
  · have hy := congrArg Prod.snd H
    have he : k=k' := by
      apply Fin.ext
      simp only [orderedRectPinPhysicalSite] at hy
      omega
    subst k'
    have hx := congrArg Prod.fst H
    have hb : b=b' := by
      cases b <;> cases b' <;> simp [orderedRectPinPhysicalSite] at hx ⊢ <;> omega
    subst b'
    rfl

theorem orderedRectPinPhysicalSite_interior_iff (n h : ℕ) (z : RectPinVertex n h) :
    orderedRectPinPhysicalSite n h z ∈ orderedRectPlusDomain n h ↔
      z∉rectPinBottom n h ∪ rectPinPositive n h := by
  rcases z with ⟨i,j⟩|⟨b,k⟩
  · have hi := i.isLt
    have hj := j.isLt
    simp only [orderedRectPinPhysicalSite,orderedRectPlusDomain,Set.mem_setOf_eq,rectPinPositive,
      rectPinBottom,rectPinTop,rectPinSides,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
      true_and,or_false,Fin.ext_iff,Fin.val_zero,Fin.val_last]
    omega
  · cases b <;> simp [orderedRectPinPhysicalSite,orderedRectPlusDomain,rectPinPositive,rectPinSides] <;> omega

theorem orderedRectPinPhysicalSite_edge_neighbor (n h : ℕ) (e : RectPinEdge n h) :
    orderedRectPhysicalNeighbor (orderedRectPinPhysicalSite n h (rectPinSrc e))
      (orderedRectPinPhysicalSite n h (rectPinDst e)) := by
  rcases e with (⟨x,j⟩|⟨x,j⟩)|⟨b,j⟩
  · exact Or.inl ⟨rfl,by simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst]⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,by
      simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst]⟩))
  · cases b
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst,
        rectInteriorRow],by simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst,
        rectInteriorRow],by simp [orderedRectPinPhysicalSite,rectPinSrc,rectPinDst]⟩))

theorem orderedRectPinPhysical_crossing_neighbor (n h : ℕ) (x y : ℤ×ℤ)
    (hx : x∈orderedRectPlusDomain n h) (hy : y∉orderedRectPlusDomain n h)
    (hxy : orderedRectPhysicalNeighbor x y) :
    ∃ e : RectPinEdge n h,
      (orderedRectPinPhysicalSite n h (rectPinSrc e)=x ∧
        orderedRectPinPhysicalSite n h (rectPinDst e)=y) ∨
      (orderedRectPinPhysicalSite n h (rectPinSrc e)=y ∧
        orderedRectPinPhysicalSite n h (rectPinDst e)=x) := by
  change 0≤x.1 ∧ x.1≤n ∧ 1≤x.2 ∧ x.2≤h at hx
  change ¬(0≤y.1 ∧ y.1≤n ∧ 1≤y.2 ∧ y.2≤h) at hy
  obtain ⟨hx₀,hx₁,hx₂,hx₃⟩ := hx
  let i : Fin (n+1) := ⟨x.1.toNat,by omega⟩
  let j : Fin h := ⟨(x.2-1).toNat,by omega⟩
  have hi : (i.val:ℤ)=x.1 := Int.toNat_of_nonneg hx₀
  have hj : (j.val:ℤ)+1=x.2 := by
    have hh := Int.toNat_of_nonneg (show 0≤x.2-1 by omega)
    change (j.val:ℤ)=x.2-1 at hh
    omega
  rcases hxy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hxH : x.2=h := by omega
    refine ⟨.inl (.inl (i,Fin.last h)),Or.inl ⟨?_,?_⟩⟩
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinSrc,hi,hxH]
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinDst,hi,h₁,hxH] <;> omega
  · have hxB : x.2=1 := by omega
    refine ⟨.inl (.inl (i,0)),Or.inr ⟨?_,?_⟩⟩
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinSrc,hi,h₁,hxB] <;> omega
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinDst,hi,hxB]
  · have hxR : x.1=n := by omega
    refine ⟨.inr (true,j),Or.inr ⟨?_,?_⟩⟩
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinSrc,hj,h₁,hxR] <;> omega
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinDst,rectInteriorRow,hj,hxR]
  · have hxL : x.1=0 := by omega
    refine ⟨.inr (false,j),Or.inr ⟨?_,?_⟩⟩
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinSrc,hj,h₁,hxL] <;> omega
    · apply Prod.ext <;> simp [orderedRectPinPhysicalSite,rectPinDst,rectInteriorRow,hj,hxL]

end TFIMCKG
