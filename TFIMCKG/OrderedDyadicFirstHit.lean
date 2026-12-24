module
public import TFIMCKG.OrderedAnnulusFirstHit
public import TFIMCKG.FiniteFKAssociation

/-! First outward hit of an intrinsic physical path. The stopping
prefix includes the crossing bond and is contained in the closed
target-radius ball, even when the original path wanders outside it. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*}

theorem orderedFK_firstHit_closed_ball
    (s d : E → V) (r : V → ℕ)
    (hNear : ∀ e, r (s e)≤r (d e)+1 ∧ r (d e)≤r (s e)+1)
    (a : E → Bool) (j : ℕ) {x y : V} (hx : r x<j) (hy : j≤r y)
    (hxy : fkIntrinsicConnected s d a x y) :
    ∃ z, r z=j ∧ fkIntrinsicConnected s d
      (orderedAnnulusRegionMask s d (fun v => r v≤j) a) x z ∧
      fkIntrinsicConnected s d a z y := by
  let R := fun v => r v<j
  let S := fun v => r v≤j
  obtain ⟨e,u,v,he,hu,hv,hDir,hPrefix⟩ :=
    orderedFKIntrinsic_first_crossing s d R a hx (by exact not_lt.mpr hy) hxy
  have hUV : r v≤r u+1 := by
    have h := hNear e
    rcases hDir with ⟨hs,hd⟩|⟨hd,hs⟩
    · simpa only [hs,hd] using h.2
    · simpa only [hs,hd] using h.1
  have hu' : r u<j := hu
  have hv' : j≤r v := not_lt.mp hv
  have hvj : r v=j := by omega
  have hMask : orderedAnnulusRegionMask s d R a ≤ orderedAnnulusRegionMask s d S a := by
    intro f
    by_cases ht : R (s f) ∧ R (d f)
    · have hs : S (s f) ∧ S (d f) := ⟨ht.1.le,ht.2.le⟩
      simp [orderedAnnulusRegionMask,ht,hs]
    · simp [orderedAnnulusRegionMask,ht]
  have hPrefix' := fkIntrinsicConnected_mono hMask hPrefix
  have hEdge : fkIntrinsicConnected s d (orderedAnnulusRegionMask s d S a) u v := by
    have hSu : S u := hu'.le
    have hSv : S v := hvj.le
    rcases hDir with ⟨hs,hd⟩|⟨hd,hs⟩
    · exact Relation.EqvGen.rel _ _ ⟨e,by simp [orderedAnnulusRegionMask,he,hs,hd,hSu,hSv],hs,hd⟩
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨e,by simp [orderedAnnulusRegionMask,he,hs,hd,hSu,hSv],hs,hd⟩)
  refine ⟨v,hvj,Relation.EqvGen.trans _ _ _ hPrefix' hEdge,?_⟩
  have hAmbient : orderedAnnulusRegionMask s d S a ≤ a := by
    intro f
    cases h : a f <;> simp [orderedAnnulusRegionMask,h]
  exact Relation.EqvGen.trans _ _ _ (fkIntrinsicConnected_mono hAmbient
    (Relation.EqvGen.trans _ _ _ hPrefix' hEdge)).symm hxy

theorem orderedFK_closed_ball_mono
    (s d : E → V) (r : V → ℕ) (a : E → Bool) {k l : ℕ} (hkl : k≤l) :
    orderedAnnulusRegionMask s d (fun v => r v≤k) a ≤
      orderedAnnulusRegionMask s d (fun v => r v≤l) a := by
  intro f
  by_cases hk : r (s f)≤k ∧ r (d f)≤k
  · have hl : r (s f)≤l ∧ r (d f)≤l := ⟨hk.1.trans hkl,hk.2.trans hkl⟩
    simp [orderedAnnulusRegionMask,hk,hl]
  · simp [orderedAnnulusRegionMask,hk]

end TFIMCKG
