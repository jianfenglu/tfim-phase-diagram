module
public import TFIMCKG.OrderedDisplacedSquareIncidence
public import TFIMCKG.OrderedPhysicalShiftSqueeze
public import TFIMCKG.OrderedShiftedBoxLimit
public import TFIMCKG.OrderedInsetPhysicalBondIndex

/-! The fixed countable ambient marks are actual square-lattice
unoriented bonds and sites. The bridge key is an unordered pair
of physical endpoints, so a mesh incidence orientation reversal
does not change its tag. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

abbrev OrderedFKRawPhysicalTag := Sym2 (ℤ×ℤ) ⊕ (ℤ×ℤ)

def orderedFKCenteredRawTag (R : ℕ) :
    OrderedRectBond (2*R) (2*R) ⊕ Site (2*R+1) → OrderedFKRawPhysicalTag
  | .inl e=>.inl s(orderedCenteredPhysicalSite R (orderedRectBondSrc e),
      orderedCenteredPhysicalSite R (orderedRectBondDst e))
  | .inr x=>.inr (orderedCenteredPhysicalSite R x)

def OrderedFKAmbientTag := {z : OrderedFKRawPhysicalTag // ∃ R : ℕ, ∃ x,orderedFKCenteredRawTag R x=z}

instance : Countable OrderedFKAmbientTag :=
  inferInstanceAs (Countable {z : OrderedFKRawPhysicalTag // ∃ R : ℕ, ∃ x,orderedFKCenteredRawTag R x=z})

instance : MeasurableSpace OrderedFKAmbientTag := ⊤

instance : MeasurableSingletonClass OrderedFKAmbientTag :=
  ⟨fun _=>by trivial⟩

def orderedFKCenteredTag (R : ℕ) (z : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
    OrderedFKAmbientTag :=
  ⟨orderedFKCenteredRawTag R z,⟨R,z,rfl⟩⟩

def orderedFKAmbientIsDeath (z : OrderedFKAmbientTag) : Bool :=
  match z.val with
  | .inl _=>false
  | .inr _=>true

theorem orderedFKCenteredRawTag_injective (R : ℕ) :
    Function.Injective (orderedFKCenteredRawTag R) := by
  intro x y h
  rcases x with e|x <;> rcases y with f|y
  · apply congrArg Sum.inl
    have hsym :=
      Sym2.eq_iff.mp (Sum.inl.inj h)
    rcases hsym with hsym|hsym
    · exact orderedRectBond_eq (orderedCenteredPhysicalSite_inj R hsym.1)
        (orderedCenteredPhysicalSite_inj R hsym.2)
    · exact (orderedRectForward_not_rev (orderedRectBond_forward f) (by
        rw [←orderedCenteredPhysicalSite_inj R hsym.1,←orderedCenteredPhysicalSite_inj R hsym.2]
        exact orderedRectBond_forward e)).elim
  · cases h
  · cases h
  · exact congrArg Sum.inr (orderedCenteredPhysicalSite_inj R (Sum.inr.inj h))

theorem orderedFKCenteredTag_injective (R : ℕ) : Function.Injective (orderedFKCenteredTag R) := by
  intro a b h
  exact orderedFKCenteredRawTag_injective R (congrArg Subtype.val h)

def orderedFKCenteredSiteEmbedding {r R dx dy : ℕ} (h : OrderedDisplacedSquareFit r R dx dy) :
    Site (2*r+1)↪Site (2*R+1) :=
  ⟨fun x=>orderedDisplacedDLRVertexEquiv h (.inl x),
    (orderedDisplacedDLRVertexEquiv h).injective.comp Sum.inl_injective⟩

def orderedFKCenteredBondEmbedding {r R dx dy : ℕ} (h : OrderedDisplacedSquareFit r R dx dy) :
    OrderedRectBond (2*r) (2*r)↪OrderedRectBond (2*R) (2*R) :=
  ⟨fun x=>orderedDisplacedDLREdgeEquiv h (.inl (.inl x)),
    (orderedDisplacedDLREdgeEquiv h).injective.comp (Sum.inl_injective.comp Sum.inl_injective)⟩

theorem orderedFKCenteredEmbedding_incidence {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) (z : OrderedRectBond (2*r) (2*r)) :
    (orderedFKCenteredSiteEmbedding h (orderedRectBondSrc z)=
        orderedRectBondSrc (orderedFKCenteredBondEmbedding h z) ∧
      orderedFKCenteredSiteEmbedding h (orderedRectBondDst z)=
        orderedRectBondDst (orderedFKCenteredBondEmbedding h z)) ∨
    (orderedFKCenteredSiteEmbedding h (orderedRectBondSrc z)=
        orderedRectBondDst (orderedFKCenteredBondEmbedding h z) ∧
      orderedFKCenteredSiteEmbedding h (orderedRectBondDst z)=
        orderedRectBondSrc (orderedFKCenteredBondEmbedding h z)) :=
  orderedDisplacedDLR_incidence h (.inl (.inl z))

theorem orderedFKCenteredEmbedding_tag {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy)
    (hc : orderedDisplacedSquareCenter r R dx dy=0)
    (z : OrderedRectBond (2*r) (2*r)⊕Site (2*r+1)) :
    orderedFKCenteredTag R
      ((orderedFKCenteredBondEmbedding h).sumMap (orderedFKCenteredSiteEmbedding h) z)=
      orderedFKCenteredTag r z := by
  have H (x : Site (2*r+1)) : orderedCenteredPhysicalSite R (orderedFKCenteredSiteEmbedding h x)=
      orderedCenteredPhysicalSite r x := by
    rw [show orderedFKCenteredSiteEmbedding h x=orderedDisplacedDLRVertexEquiv h (.inl x) from rfl,
      orderedDisplacedDLR_innerPhysical h x,hc,add_zero]
  apply Subtype.ext
  cases z with
  | inl e =>
    change Sum.inl s(orderedCenteredPhysicalSite R (orderedRectBondSrc (orderedFKCenteredBondEmbedding h e)),
      orderedCenteredPhysicalSite R (orderedRectBondDst (orderedFKCenteredBondEmbedding h e))) =
      Sum.inl s(orderedCenteredPhysicalSite r (orderedRectBondSrc e),
        orderedCenteredPhysicalSite r (orderedRectBondDst e))
    apply congrArg Sum.inl
    apply Sym2.eq_iff.mpr
    rcases orderedFKCenteredEmbedding_incidence h e with he|he
    · exact .inl ⟨by rw [←he.1,H],by rw [←he.2,H]⟩
    · exact .inr ⟨by rw [←he.2,H],by rw [←he.1,H]⟩
  | inr x =>
    exact congrArg Sum.inr (H x)

theorem orderedFKCenteredFit (r R : ℕ) (hlt : r<R) :
    ∃ dx dy,OrderedDisplacedSquareFit r R dx dy ∧ orderedDisplacedSquareCenter r R dx dy=0 := by
  let a := R-r
  have ha : 0<(a:ℤ) := by
    have h : 0<a := Nat.sub_pos_of_lt hlt
    exact_mod_cast h
  have h0 : -(a:ℤ)<(0:ℤ) ∧ (0:ℤ)<(a:ℤ) := ⟨by omega,ha⟩
  obtain ⟨dx,dy,fit,center⟩ := orderedDisplacedSquareFit_for_center r a (0,0) h0 h0
  have hsum : r+a=R := Nat.add_sub_of_le hlt.le
  rw [hsum] at fit center
  exact ⟨dx,dy,fit,center⟩

theorem orderedFKAmbientTag_eventually_fits (z : OrderedFKAmbientTag) :
    ∀ᶠ R : ℕ in Filter.atTop,∃ x,orderedFKCenteredTag R x=z := by
  obtain ⟨r,zr,hzr⟩ := z.property
  have hz : orderedFKCenteredTag r zr=z := Subtype.ext hzr
  apply Filter.eventually_atTop.mpr
  refine ⟨r,fun R hR=>?_⟩
  rcases eq_or_lt_of_le hR with he|hlt
  · subst R
    exact ⟨zr,hz⟩
  · obtain ⟨dx,dy,fit,center⟩ := orderedFKCenteredFit r R hlt
    exact ⟨_,(orderedFKCenteredEmbedding_tag fit center zr).trans hz⟩

end TFIMCKG
