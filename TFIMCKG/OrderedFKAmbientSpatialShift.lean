module
public import TFIMCKG.OrderedFKAmbientDyadicLaw

/-! Literal translations of the shared site and unordered bridge keys.
Existence of the translated native tag uses a genuine displaced
finite-square embedding, not closure of arbitrary unordered pairs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical

def orderedFKShiftMargin (c : ℤ×ℤ) : ℕ := max c.1.natAbs c.2.natAbs+1

theorem orderedFKDisplacedFit_shift (r : ℕ) (c : ℤ×ℤ) :
    ∃ dx dy,OrderedDisplacedSquareFit r (r+orderedFKShiftMargin c) dx dy ∧
      orderedDisplacedSquareCenter r (r+orderedFKShiftMargin c) dx dy=c := by
  let a := orderedFKShiftMargin c
  have h₁ : c.1.natAbs<a := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have h₂ : c.2.natAbs<a := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  exact orderedDisplacedSquareFit_for_center r a c
    (orderedCoord_gt_negNatAbs c.1 a h₁) (orderedCoord_gt_negNatAbs c.2 a h₂)

def orderedFKRawTagShift (c : ℤ×ℤ) : OrderedFKRawPhysicalTag→OrderedFKRawPhysicalTag
  | .inl b => .inl (Sym2.map (fun x=>x+c) b)
  | .inr x => .inr (x+c)

theorem orderedFKDisplacedEmbedding_rawTag {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) (c : ℤ×ℤ)
    (hc : orderedDisplacedSquareCenter r R dx dy=c)
    (z : OrderedRectBond (2*r) (2*r)⊕Site (2*r+1)) :
    orderedFKCenteredRawTag R
      ((orderedFKCenteredBondEmbedding h).sumMap (orderedFKCenteredSiteEmbedding h) z)=
      orderedFKRawTagShift c (orderedFKCenteredRawTag r z) := by
  have H (x : Site (2*r+1)) : orderedCenteredPhysicalSite R (orderedFKCenteredSiteEmbedding h x)=
      orderedCenteredPhysicalSite r x+c := by
    rw [show orderedFKCenteredSiteEmbedding h x=orderedDisplacedDLRVertexEquiv h (.inl x) from rfl,
      orderedDisplacedDLR_innerPhysical h x,hc]
  cases z with
  | inl e =>
    change Sum.inl s(orderedCenteredPhysicalSite R (orderedRectBondSrc (orderedFKCenteredBondEmbedding h e)),
      orderedCenteredPhysicalSite R (orderedRectBondDst (orderedFKCenteredBondEmbedding h e))) =
      Sum.inl s(orderedCenteredPhysicalSite r (orderedRectBondSrc e)+c,
        orderedCenteredPhysicalSite r (orderedRectBondDst e)+c)
    apply congrArg Sum.inl
    apply Sym2.eq_iff.mpr
    rcases orderedFKCenteredEmbedding_incidence h e with he|he
    · exact .inl ⟨by rw [←he.1,H],by rw [←he.2,H]⟩
    · exact .inr ⟨by rw [←he.2,H],by rw [←he.1,H]⟩
  | inr x =>
    exact congrArg Sum.inr (H x)

def orderedFKAmbientTagShift (c : ℤ×ℤ) (z : OrderedFKAmbientTag) : OrderedFKAmbientTag :=
  ⟨orderedFKRawTagShift c z.val,by
    obtain ⟨r,w,hw⟩ := z.property
    obtain ⟨dx,dy,h,hc⟩ := orderedFKDisplacedFit_shift r c
    refine ⟨_,(orderedFKCenteredBondEmbedding h).sumMap (orderedFKCenteredSiteEmbedding h) w,?_⟩
    rw [orderedFKDisplacedEmbedding_rawTag h c hc w,hw]⟩

theorem orderedFKDisplacedEmbedding_tagShift {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) (c : ℤ×ℤ)
    (hc : orderedDisplacedSquareCenter r R dx dy=c)
    (z : OrderedRectBond (2*r) (2*r)⊕Site (2*r+1)) :
    orderedFKCenteredTag R
      ((orderedFKCenteredBondEmbedding h).sumMap (orderedFKCenteredSiteEmbedding h) z)=
      orderedFKAmbientTagShift c (orderedFKCenteredTag r z) :=
  Subtype.ext (orderedFKDisplacedEmbedding_rawTag h c hc z)

theorem orderedFKAmbientTagShift_neg (c : ℤ×ℤ) (z : OrderedFKAmbientTag) :
    orderedFKAmbientTagShift (-c) (orderedFKAmbientTagShift c z)=z := by
  apply Subtype.ext
  rcases z with ⟨a,_⟩
  rcases a with a|a
  · change Sum.inl (Sym2.map (fun x=>x+(-c)) (Sym2.map (fun x=>x+c) a))=Sum.inl a
    simp [Sym2.map_map,Function.comp_def]
  · change Sum.inr ((a+c)+(-c))=Sum.inr a
    simp

def orderedFKAmbientIndexShift (c : ℤ×ℤ) (z : OrderedFKDyadicIndex OrderedFKAmbientTag) :
    OrderedFKDyadicIndex OrderedFKAmbientTag :=
  (orderedFKAmbientTagShift c z.1,z.2)

theorem orderedFKAmbientIndexShift_neg (c : ℤ×ℤ) (z : OrderedFKDyadicIndex OrderedFKAmbientTag) :
    orderedFKAmbientIndexShift (-c) (orderedFKAmbientIndexShift c z)=z :=
  Prod.ext (orderedFKAmbientTagShift_neg c z.1) rfl

def orderedFKAmbientCodeShift (c : ℤ×ℤ) (C : OrderedFKAmbientDyadicCode) :
    OrderedFKAmbientDyadicCode :=
  C∘orderedFKAmbientIndexShift c

theorem orderedFKAmbientCodeShift_neg (c : ℤ×ℤ) (C : OrderedFKAmbientDyadicCode) :
    orderedFKAmbientCodeShift c (orderedFKAmbientCodeShift (-c) C)=C := by
  funext z
  exact congrArg C (orderedFKAmbientIndexShift_neg c z)

theorem orderedFKAmbientCodeShift_measurable (c : ℤ×ℤ) : Measurable (orderedFKAmbientCodeShift c) :=
  Measurable.of_eval (fun z=>measurable_pi_apply (orderedFKAmbientIndexShift c z))

end TFIMCKG
