module
public import TFIMCKG.OrderedAnnulusLiteralContactMass
public import TFIMCKG.OrderedAnnulusPhysicalProfile

/-! The two named-label joining choices at one actual profile.
Regular tree children use consecutive qualifying contacts; each
genuine positive nonregular contact chooses a full-clock parent
and keeps its physical unrolled offset across the seam. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulusSquareDecoded_mask (B M j : ℕ) (x : OrderedAnnulusPhysicalProfile B M j) :
    orderedAnnulusRegionMask (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        (orderedAnnulusSquareR B M j) (orderedAnnulusSquareDecoded B M j x) =
      orderedAnnulusSquareDecoded B M j x := by
  funext e
  unfold orderedAnnulusSquareDecoded orderedAnnulusDecodeProfile orderedAnnulusRegionMask
  by_cases he : orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M e) ∧
      orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M e)
  · simp [he]
  · simp [he]

theorem orderedAnnulusGoodAt_fullWindows (B M j n a : ℕ) (hB : j≤B) (hjn : j<n) (ha : 0<a)
    (x : OrderedAnnulusPhysicalProfile B M j) (hx : orderedAnnulusSquareGoodAt B M j n a hB x) :
    let w := orderedAnnulusSquareDecoded B M j x
    let F := orderedAnnulusCenteredFit B j hB
    let Active := orderedAnnulusSquareActiveAt B M j n x
    orderedAnnulusGoodFaceWindows (2*j) a
      (fun p => ∃ k,(p%(8*j),k)∈orderedAnnulusFullContacts j M (orderedAnnulusAmbientClockLabels F w) Active) := by
  have hh := orderedAnnulusFourFaceGood_contacts B n j M a hjn hB ha
    (orderedAnnulusSquareDecoded B M j x) hx
  let C (w : OES B M → Bool) := orderedAnnulusGoodFaceWindows (2*j) a
    (fun p => ∃ k,(p%(8*j),k)∈orderedAnnulusFullContacts j M
      (orderedAnnulusAmbientClockLabels (orderedAnnulusCenteredFit B j hB) w)
      (orderedAnnulusActiveLabels (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        w (orderedAnnulusSquareSource B M n) (orderedAnnulusSquareFront B M j)))
  exact Eq.mp (congrArg C (orderedAnnulusSquareDecoded_mask B M j x)) hh

theorem orderedAnnulusFullContacts_to_measured {L : Type*}
    (j M : ℕ) (label : ℕ × Fin (M+1) → L) (A : Finset L) (u : ℝ) (hu : u≤1)
    {z : ℕ×L} (hz : z∈orderedAnnulusFullContacts j M label A) :
    z∈orderedAnnulusMeasuredList j M label A u := by
  rcases z with ⟨p,k⟩
  unfold orderedAnnulusFullContacts at hz
  obtain ⟨hm,hPos,hL⟩ := Finset.mem_filter.mp hz
  obtain ⟨hp,hA⟩ := Finset.mem_product.mp hm
  exact orderedAnnulusMeasuredList_full j M label A u p k (Finset.mem_range.mp hp) hA hPos hu hL

theorem orderedAnnulusGoodWindows_measured_of_full {L : Type*}
    (j a M : ℕ) (label : ℕ × Fin (M+1) → L) (A : Finset L) (u : ℝ) (hu : u≤1)
    (h : orderedAnnulusGoodFaceWindows (2*j) a
      (fun p => ∃ k,(p%(8*j),k)∈orderedAnnulusFullContacts j M label A)) :
    orderedAnnulusGoodFaceWindows (2*j) a
      (fun p => ∃ k,(p%(8*j),k)∈orderedAnnulusMeasuredList j M label A u) := by
  intro q b hb hL
  obtain ⟨t,ht,ht',k,hk⟩ := h q b hb hL
  exact ⟨t,ht,ht',k,orderedAnnulusFullContacts_to_measured j M label A u hu hk⟩

theorem orderedAnnulus_measured_regular_pair {L : Type*}
    (j a M : ℕ) (ha : 0<a) (haj : a+1≤2*j)
    (label : ℕ × Fin (M+1) → L) (A : Finset L) (u : ℝ) (hu : u≤1)
    (de : ℕ×L)
    (h : orderedAnnulusGoodFaceWindows (2*j) a
      (fun p => ∃ k,(p%(8*j),k)∈orderedAnnulusFullContacts j M label A))
    (k : L) :
    let C := orderedAnnulusMeasuredList j M label A u
    let len := (orderedAnnulusSortedContacts C).length
    let name := fun i => (orderedAnnulusContactAt C de i).2
    k∈orderedAnnulusRegularLabels len name → k≠name 0 →
    let parent := orderedAnnulusRegularParent len name k
    ∃ p l, p<8*j ∧ l≤2*a ∧
      0<orderedAnnulusFaceOffset j p ∧ 0<orderedAnnulusFaceOffset j (p+l) ∧
      u≤orderedAnnulusClockVolume M label p parent ∧
      u≤orderedAnnulusClockVolume M label (p+l) k ∧ parent≠k := by
  dsimp only
  intro hk hRoot
  let C := orderedAnnulusMeasuredList j M label A u
  let len := (orderedAnnulusSortedContacts C).length
  let name := fun i => (orderedAnnulusContactAt C de i).2
  let i := orderedAnnulusLabelRank len name k
  let v := orderedAnnulusContactAt C de (i-1)
  let w := orderedAnnulusContactAt C de i
  have hPer : ∀ z∈C,z.1<8*j := by
    rintro ⟨p,k⟩ he
    exact ((orderedAnnulusMeasuredList_mem j M label A u p k).mp he).1
  have hh := orderedAnnulusMeasuredParent_gap j a ha haj C de hPer
    (orderedAnnulusGoodWindows_measured_of_full j a M label A u hu h) k hk hRoot
  change v∈C ∧ w∈C ∧ w.2=k ∧ v.2≠w.2 ∧ v.1≤w.1 ∧ w.1-v.1≤2*a at hh
  obtain ⟨hv,hw,he,hNe,hOrd,hShort⟩ := hh
  have hv' := (orderedAnnulusMeasuredList_mem j M label A u v.1 v.2).mp hv
  have hw' := (orderedAnnulusMeasuredList_mem j M label A u w.1 w.2).mp hw
  refine ⟨v.1,w.1-v.1,hv'.1,hShort,hv'.2.2.1,?_,hv'.2.2.2,?_,?_⟩
  · rw [Nat.add_sub_of_le hOrd]
    exact hw'.2.2.1
  · rw [Nat.add_sub_of_le hOrd,← he]
    exact hw'.2.2.2
  · change v.2≠k
    exact fun h => hNe (h.trans he.symm)

theorem orderedAnnulusAmbientVolume_period (B j M : ℕ) (hB : j≤B) (hj : 0<j)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) (k : OrderedAnnulusAmbientOldClass B M w) (p : ℕ) :
    orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w (p%(8*j)) k =
      orderedAnnulusMeasuredVolume (orderedAnnulusCenteredFit B j hB) w p k := by
  unfold orderedAnnulusMeasuredVolume orderedAnnulusClockVolume orderedAnnulusClockWindow orderedAnnulusAmbientClockLabels
  simp only [orderedAnnulusClockVertex_mod hj]

theorem orderedAnnulusLiteralAttach_choose (B j a M : ℕ) (hB : j≤B) (hj : 0<j)
    (ha : 0<a) (haj : a+1≤2*j) (u : ℝ) (hu : u≤1)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (A : Finset (OrderedAnnulusAmbientOldClass B M w)) (k : OrderedAnnulusAmbientOldClass B M w)
    (p : Fin (2*(4*j))) :
    let F := orderedAnnulusCenteredFit B j hB
    let L := orderedAnnulusAmbientClockLabels F w
    orderedAnnulusGoodFaceWindows (2*j) a
      (fun q => ∃ m,(q%(8*j),m)∈orderedAnnulusFullContacts j M L A) →
    (¬∃ q,(q,k)∈orderedAnnulusMeasuredList j M L A u) →
    p∈orderedAnnulusPositiveContacts B j M hB w k →
    ∃ l k', l≤2*a ∧ k'≠k ∧ 0<orderedAnnulusFaceOffset j p.val ∧
      0<orderedAnnulusFaceOffset j (p.val+l) ∧
      ((p.val+l)%(8*j),k')∈orderedAnnulusMeasuredList j M L A u ∧
      orderedAnnulusMeasuredVolume F w (p.val+l) k'=1 := by
  dsimp only
  intro hG hNR hp
  let F := orderedAnnulusCenteredFit B j hB
  let L := orderedAnnulusAmbientClockLabels F w
  have hp' := (orderedAnnulusPositiveContacts_mem B j M hB w k p).mp hp
  have hPos := (Finset.mem_filter.mp hp'.1).2
  obtain ⟨q,k',hq,hq',hne,hM,hV⟩ :=
    orderedAnnulusMeasured_near_full j a M ha haj u hu L A hG p.val k hNR
  refine ⟨q-p.val,k',by omega,hne,hPos,?_,?_,?_⟩
  · have hPos' := ((orderedAnnulusMeasuredList_mem j M L A u (q%(8*j)) k').mp hM).2.2.1
    rw [Nat.add_sub_of_le hq.le]
    have hh : (q%(8*j))%(2*j)=q%(2*j) := by
      rw [show 8*j=(2*j)*4 by omega]
      exact Nat.mod_mod_of_dvd q (dvd_mul_right (2*j) 4)
    change 0<q%(2*j)
    rw [← hh]
    exact hPos'
  · rwa [Nat.add_sub_of_le hq.le]
  · rw [Nat.add_sub_of_le hq.le,← orderedAnnulusAmbientVolume_period B j M hB hj]
    exact hV

end TFIMCKG
