module
public import TFIMCKG.OrderedAnnulusMeasuredAttachChoice

/-! The measured chosen list supplies exactly the k−1 actual
cluster-label tests, with a nonempty regular tree forced by the
good-profile condition. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {L : Type*}

theorem orderedAnnulusMeasuredRegular_eq (S : Finset (ℕ×L)) (default : ℕ×L) :
    orderedAnnulusRegularLabels (orderedAnnulusSortedContacts S).length
      (fun i => (orderedAnnulusContactAt S default i).2) = S.image Prod.snd := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨orderedAnnulusContactAt S default i,
      orderedAnnulusContactAt_mem S default i (Finset.mem_range.mp hi),h⟩
  · intro hx
    obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,he⟩ := orderedAnnulusContactAt_surjective S default z hz
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,(congrArg Prod.snd he).trans h⟩

theorem orderedAnnulusMeasured_tests_card
    (j a M : ℕ) (ha : 0<a) (hj : a+1≤2*j) (u : ℝ) (hu : u≤1)
    (label : ℕ × Fin (M+1) → L) (active : Finset L) (default : ℕ × L)
    (hGood : orderedAnnulusGoodFaceWindows (2*j) a
      (fun q => ∃ k, (q%(8*j),k)∈orderedAnnulusFullContacts j M label active)) :
    let S := orderedAnnulusMeasuredList j M label active u
    let R := orderedAnnulusRegularLabels (orderedAnnulusSortedContacts S).length
      (fun i => (orderedAnnulusContactAt S default i).2)
    let root := (orderedAnnulusContactAt S default 0).2
    root ∈ R ∧ R ⊆ active ∧ (orderedAnnulusTestLabels active R root).card = active.card-1 := by
  dsimp only
  let S := orderedAnnulusMeasuredList j M label active u
  let R := orderedAnnulusRegularLabels (orderedAnnulusSortedContacts S).length
    (fun i => (orderedAnnulusContactAt S default i).2)
  let root := (orderedAnnulusContactAt S default 0).2
  obtain ⟨q,_,_,k,hk⟩ := orderedAnnulusGoodFaceWindows_next ha hj hGood 0
  unfold orderedAnnulusFullContacts at hk
  obtain ⟨hL,hNotCorner,hF⟩ := Finset.mem_filter.mp hk
  obtain ⟨hR,hActive⟩ := Finset.mem_product.mp hL
  have hS := orderedAnnulusMeasuredList_full j M label active u (q%(8*j)) k
    (Finset.mem_range.mp hR) hActive hNotCorner hu hF
  obtain ⟨i,hi,he⟩ := orderedAnnulusContactAt_surjective S default (q%(8*j),k) hS
  have h₀ : 0 < (orderedAnnulusSortedContacts S).length := by omega
  have hRoot : root ∈ R := by
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr h₀,rfl⟩
  have hSub : R ⊆ active := by
    unfold R
    rw [orderedAnnulusMeasuredRegular_eq]
    intro x hx
    obtain ⟨⟨z,k⟩,hk,rfl⟩ := Finset.mem_image.mp hx
    exact ((orderedAnnulusMeasuredList_mem j M label active u z k).mp hk).2.1
  exact ⟨hRoot,hSub,orderedAnnulusTestLabels_card active R root hSub hRoot⟩

end TFIMCKG
