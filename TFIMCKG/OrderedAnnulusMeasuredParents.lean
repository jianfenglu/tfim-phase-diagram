module
public import TFIMCKG.OrderedAnnulusAmbientMeasured
public import TFIMCKG.OrderedAnnulusRegularGap

/-! Instantiate the ranked regular-label parent with the actual
measured contact list. Adjacent chosen endpoints share a site or
are at most two face-window lengths apart in physical perimeter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L : Type*}

theorem orderedAnnulusContactAt_mem (S : Finset (ℕ × L)) (default : ℕ × L) (i : ℕ)
    (hi : i<(orderedAnnulusSortedContacts S).length) :
    orderedAnnulusContactAt S default i ∈ S := by
  apply (orderedAnnulusSortedContacts_mem S _).mp
  unfold orderedAnnulusContactAt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem orderedAnnulusMeasuredParent_gap
    (j a : ℕ) (ha : 0<a) (hj : a+1≤2*j)
    (S : Finset (ℕ×L)) (default : ℕ×L)
    (hPer : ∀ z ∈ S, z.1<8*j)
    (hGood : orderedAnnulusGoodFaceWindows (2*j) a (fun q => ∃ k, (q%(8*j),k)∈S))
    (x : L) :
    let len := (orderedAnnulusSortedContacts S).length
    let label := fun i => (orderedAnnulusContactAt S default i).2
    x ∈ orderedAnnulusRegularLabels len label → x ≠ label 0 →
    let i := orderedAnnulusLabelRank len label x
    let A := orderedAnnulusContactAt S default (i-1)
    let B := orderedAnnulusContactAt S default i
    A ∈ S ∧ B ∈ S ∧ B.2=x ∧ A.2≠B.2 ∧ A.1≤B.1 ∧ B.1-A.1≤2*a := by
  dsimp only
  intro hx hx₀
  let len := (orderedAnnulusSortedContacts S).length
  let label := fun i => (orderedAnnulusContactAt S default i).2
  let i := orderedAnnulusLabelRank len label x
  let A := orderedAnnulusContactAt S default (i-1)
  let B := orderedAnnulusContactAt S default i
  obtain ⟨h₁,h₂,hx',hPar,hReg,hRank⟩ := orderedAnnulusRegularParent_rank len label x hx hx₀
  have hiPos : 0 < i := h₁
  have hiLen : i < len := h₂
  have hMem₁ : A ∈ S := orderedAnnulusContactAt_mem S default (i-1) (by omega)
  have hMem₂ : B ∈ S := orderedAnnulusContactAt_mem S default i h₂
  have hDifferent : A.2≠B.2 := by
    intro h
    have hh : orderedAnnulusRegularParent len label x=x := hPar.symm.trans (h.trans hx')
    rw [hh] at hRank
    exact (Nat.lt_irrefl _ hRank).elim
  have hOrd : A.1≤B.1 :=
    orderedAnnulusContactAt_monotone S default (i-1) i (Nat.sub_le ..) h₂
  refine ⟨hMem₁,hMem₂,hx',hDifferent,hOrd,?_⟩
  rcases lt_or_eq_of_le hOrd with hlt|he
  · apply orderedAnnulusGoodFaceWindows_consecutive_gap ha hj hGood _ _ hlt
    intro t ht₀ ht₁ hT
    have ht : t<8*j := ht₁.trans (hPer B hMem₂)
    rw [Nat.mod_eq_of_lt ht] at hT
    have hNext : i-1+1=i := by omega
    have hLen : i-1+1<len := hNext.symm ▸ h₂
    have ht' : t < (orderedAnnulusContactAt S default (i-1+1)).1 := by rw [hNext]; exact ht₁
    exact orderedAnnulusMeasured_no_between S default (i-1) hLen t ht₀ ht' hT
  · change B.1-A.1≤2*a
    rw [he,Nat.sub_self]
    exact Nat.zero_le _

end TFIMCKG
