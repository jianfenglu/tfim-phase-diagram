module
public import TFIMCKG.OrderedAnnulusMeasuredParents

/-! Every positive contact of a nonregular label has an actual
chosen full-clock regular partner within two good-window lengths.
The forward unrolled offset retains the wrap for the route proof. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {L : Type*}

def orderedAnnulusFullContacts (j M : ℕ) (label : ℕ × Fin (M+1) → L) (active : Finset L) :
    Finset (ℕ × L) :=
  ((Finset.range (8*j)).product active).filter fun z =>
    0 < orderedAnnulusFaceOffset j z.1 ∧ ∀ t, label (z.1,t)=z.2

theorem orderedAnnulusMeasured_near_full
    (j a M : ℕ) (ha : 0<a) (hj : a+1≤2*j) (u : ℝ) (hu : u≤1)
    (label : ℕ × Fin (M+1) → L) (active : Finset L)
    (hGood : orderedAnnulusGoodFaceWindows (2*j) a
      (fun q => ∃ k, (q%(8*j),k)∈orderedAnnulusFullContacts j M label active))
    (p : ℕ) (i : L)
    (hNR : ¬∃ q, (q,i) ∈ orderedAnnulusMeasuredList j M label active u) :
    ∃ q k, p<q ∧ q≤p+2*a ∧ k≠i ∧
      (q%(8*j),k)∈orderedAnnulusMeasuredList j M label active u ∧
      orderedAnnulusClockVolume M label (q%(8*j)) k=1 := by
  obtain ⟨q,hq₁,hq₂,k,hk⟩ := orderedAnnulusGoodFaceWindows_next ha hj hGood p
  unfold orderedAnnulusFullContacts at hk
  obtain ⟨hL,hNotCorner,hF⟩ := Finset.mem_filter.mp hk
  obtain ⟨hR,hActive⟩ := Finset.mem_product.mp hL
  have hM := orderedAnnulusMeasuredList_full j M label active u (q%(8*j)) k
    (Finset.mem_range.mp hR) hActive hNotCorner hu hF
  have hDifferent : k≠i := by
    intro he
    exact hNR ⟨q%(8*j),he ▸ hM⟩
  exact ⟨q,k,hq₁,hq₂,hDifferent,hM,orderedAnnulusClockVolume_full M label (q%(8*j)) k hF⟩

end TFIMCKG
