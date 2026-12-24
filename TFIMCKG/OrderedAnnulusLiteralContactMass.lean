module
public import TFIMCKG.OrderedAnnulusInwardVolume
public import TFIMCKG.OrderedAnnulusPerimeterSiteBijection
public import TFIMCKG.OrderedAnnulusMeasuredJoinTrial

/-! The same total contact length enters the physical no-inward
test, the natural-language sum over noncorner rods, and the p3
color sum over the actual positive perimeter contacts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {B j M : ℕ}

abbrev OrderedAnnulusAmbientOldClass (B M : ℕ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) :=
  Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)

def orderedAnnulusLiteralContactMass (B j M : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) : ℝ :=
  ∑ p ∈ orderedAnnulusNoncornerOffsets j,
    orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p k

theorem orderedAnnulusClockVertex_pair (B j M : ℕ) (hB : j≤B) (p : ℕ) (t : Fin (M+1)) :
    orderedAnnulusAmbientClockVertex M (orderedAnnulusCenteredFit B j hB) p t =
      (orderedAnnulusClockSite B j hB p,t) := rfl

theorem orderedAnnulusLiteralContactMass_eq_sites (B j M : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) :
    orderedAnnulusLiteralContactMass B j M hB w k =
      ∑ z∈orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j,
        orderedAnnulusClockVolume M
          (Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) z k := by
  let Q := fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
  let v (z : OrderedRectSite (2*B) (2*B)) := orderedAnnulusClockVolume M (Quotient.mk Q) z k
  have hEq (p : ℕ) : orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p k =
      v (orderedAnnulusClockSite B j hB p) := by
    unfold orderedAnnulusMeasuredVolume orderedAnnulusClockVolume v
    congr 1
  unfold orderedAnnulusLiteralContactMass
  simp_rw [hEq]
  exact orderedAnnulusClockSite_mass B j hB v

theorem orderedAnnulusLiteralContactMass_eq_inward (B j M : ℕ) (hB : j≤B) (hj : 0<j)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) :
    let s := @orderedRectBondSrc (2*B) (2*B)
    let d := @orderedRectBondDst (2*B) (2*B)
    let R := fun z : OrderedRectSite (2*B) (2*B) => j≤orderedAnnulusSiteRadius (B,B) z
    let L := Quotient.mk (fkClusterSetoid (graphFKSrc s) (graphFKDst d) w)
    orderedAnnulusLiteralContactMass B j M hB w k =
      orderedAnnulusContactLength M (orderedAnnulusCrossBonds s d R)
        (orderedAnnulusMeasuredDeathWindow M s d R L k) := by
  rw [orderedAnnulusLiteralContactMass_eq_sites]
  exact (orderedAnnulus_inward_mass_exact (M:=M) (B,B) j (by omega) (by omega) hj _ k).symm

/-- Reindex only the genuine positive contacts, putting them in
the literal finite cyclic color space. -/
def orderedAnnulusOffsetFin (j : ℕ) : {p // p∈orderedAnnulusNoncornerOffsets j} ↪ Fin (2*(4*j)) where
  toFun p := ⟨p.1,by
    have hp : p.1<8*j := Finset.mem_range.mp (Finset.mem_filter.mp p.2).1
    omega⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Fin.val h)

def orderedAnnulusPositiveContacts (B j M : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) : Finset (Fin (2*(4*j))) :=
  ((orderedAnnulusNoncornerOffsets j).attach.map (orderedAnnulusOffsetFin j)).filter
    (fun p => 0<orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p.val k)

theorem orderedAnnulusPositiveContacts_mem (B j M : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) (p : Fin (2*(4*j))) :
    p∈orderedAnnulusPositiveContacts B j M hB w k ↔
      p.val∈orderedAnnulusNoncornerOffsets j ∧
      0<orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p.val k := by
  unfold orderedAnnulusPositiveContacts
  rw [Finset.mem_filter]
  apply and_congr_left
  intro _
  constructor
  · intro hp
    obtain ⟨q,_,he⟩ := Finset.mem_map.mp hp
    have hv : q.val=p.val := congrArg Fin.val he
    exact hv ▸ q.property
  · intro hp
    exact Finset.mem_map.mpr ⟨⟨p.val,hp⟩,Finset.mem_attach _ _,Fin.ext rfl⟩

theorem orderedAnnulusLiteralContactMass_eq_positive (B j M : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) :
    orderedAnnulusLiteralContactMass B j M hB w k =
      ∑ p∈orderedAnnulusPositiveContacts B j M hB w k,
        orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p.val k := by
  let v := fun p : ℕ => orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p k
  have hv (p : ℕ) : 0≤v p := (orderedAnnulusClockVolume_mem_Icc M _ p k).1
  unfold orderedAnnulusLiteralContactMass orderedAnnulusPositiveContacts
  rw [Finset.sum_filter,Finset.sum_map]
  have hSum := Finset.sum_attach (orderedAnnulusNoncornerOffsets j) v
  rw [← hSum]
  apply Finset.sum_congr rfl
  intro p _
  change v p.val = if 0<v p.val then v p.val else 0
  by_cases hp : 0<v p.val
  · simp only [ite_eq_left hp]
  · rw [ite_eq_right hp]
    exact le_antisymm (le_of_not_gt hp) (hv p.val)

end TFIMCKG
