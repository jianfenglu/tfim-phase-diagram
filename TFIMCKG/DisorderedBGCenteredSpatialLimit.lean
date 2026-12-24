module
public import TFIMCKG.DisorderedBGFromEqualTime
public import TFIMCKG.OrderedFKOpenBoxChart
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The equal-time supplier can be given only on the actual centered
infinite-volume Born limits. Each finite free square embeds using the
translation that centers its first marked site; the second site retains
its two signed coordinate differences exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

/-- A coordinate of Z: (true,a) is +a, (false,a) is -a. The duplicate
representation of zero has identical finite-site evaluation. -/
abbrev DisorderedSignedOffset := Bool×ℕ

def disorderedCenteredIndex (R : ℕ) (a : DisorderedSignedOffset) (ha : a.2≤R) :
    Fin (2*R+1) :=
  ⟨if a.1 then R+a.2 else R-a.2, by split <;> omega⟩

def disorderedCenteredPairRadius (a b : DisorderedSignedOffset) (n : ℕ) : ℕ :=
  max a.2 b.2+n

def disorderedCenteredPairTarget (a b : DisorderedSignedOffset) (n : ℕ) :
    Site (2*disorderedCenteredPairRadius a b n+1) :=
  let R := disorderedCenteredPairRadius a b n
  (disorderedCenteredIndex R a ((le_max_left ..).trans (Nat.le_add_right ..)),
   disorderedCenteredIndex R b ((le_max_right ..).trans (Nat.le_add_right ..)))

def disorderedCenteredBornPair (K g : ℝ) (a b : DisorderedSignedOffset) (n : ℕ) : ℝ :=
  let R := disorderedCenteredPairRadius a b n
  criticalBornCorrelation (2*R+1) .free K g (criticalBoxCenter R) (disorderedCenteredPairTarget a b n)

theorem disorderedCenteredBornPair_le_one (K g : ℝ) (a b : DisorderedSignedOffset) (n : ℕ) :
    disorderedCenteredBornPair K g a b n≤1 := by
  let R := disorderedCenteredPairRadius a b n
  let L := 2*R+1
  let x := criticalBoxCenter R
  let y := disorderedCenteredPairTarget a b n
  let h := hamiltonian_isHermitian L .free K g
  let w := orderedGibbsMass (hamiltonian L .free K g) h
  change (∑ s : SpinConfig (Site L),spin (s x)*spin (s y)*w s)≤1
  calc
    _ ≤ ∑ s,w s := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_of_le_one_left (orderedGibbsMass_nonneg h s)
      cases hx : s x <;> cases hy : s y <;> norm_num [spin,hx,hy]
    _ = 1 := orderedGibbsMass_sum h

private theorem disorderedCenteredIndex_translate (a : DisorderedSignedOffset)
    {R S : ℕ} (hRS : R≤S) (hR : a.2≤R) :
    S-R+(disorderedCenteredIndex R a hR).val=
      (disorderedCenteredIndex S a (hR.trans hRS)).val := by
  cases ha : a.1 <;> simp [disorderedCenteredIndex,ha] <;> omega

theorem disorderedCenteredBornPair_mono (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (a b : DisorderedSignedOffset) : Monotone (disorderedCenteredBornPair K g a b) := by
  intro n N hn
  let R := disorderedCenteredPairRadius a b n
  let S := disorderedCenteredPairRadius a b N
  have hRS : R≤S := Nat.add_le_add_left hn _
  have hfit : S-R+(2*R+1)≤2*S+1 := by omega
  let f := orderedOpenBoxSite (S-R) (S-R) hfit hfit
  let e := orderedOpenBoxBond (S-R) (S-R) hfit hfit
  have hx : f (criticalBoxCenter R)=criticalBoxCenter S := by
    apply Prod.ext <;> apply Fin.ext <;> change S-R+R=S <;> omega
  have hy : f (disorderedCenteredPairTarget a b n)=disorderedCenteredPairTarget a b N := by
    apply Prod.ext <;> apply Fin.ext
    · exact disorderedCenteredIndex_translate a hRS ((le_max_left ..).trans (Nat.le_add_right ..))
    · exact disorderedCenteredIndex_translate b hRS ((le_max_right ..).trans (Nat.le_add_right ..))
  have h := criticalBornCorrelation_le_of_bandGraph (embeddingComplementEquiv f)
    (embeddingComplementEquiv e) (orderedOpenBoxBond_incidence (S-R) (S-R) hfit hfit)
    K g hK hg (criticalBoxCenter R) (disorderedCenteredPairTarget a b n)
  change _ ≤ criticalBornCorrelation (2*S+1) .free K g
    (f (criticalBoxCenter R)) (f (disorderedCenteredPairTarget a b n)) at h
  rw [hx,hy] at h
  exact h

/-- This supremum is the limit along actual free boxes centered at the
first observation, not a supplied infinite-volume identification. -/
def disorderedCenteredBornPairLimit (K g : ℝ) (a b : DisorderedSignedOffset) : ℝ :=
  ⨆ n : ℕ,disorderedCenteredBornPair K g a b n

theorem disorderedCenteredBornPair_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (a b : DisorderedSignedOffset) :
    Tendsto (disorderedCenteredBornPair K g a b) atTop (𝓝 (disorderedCenteredBornPairLimit K g a b)) := by
  apply tendsto_atTop_ciSup (disorderedCenteredBornPair_mono K g hK hg a b)
  exact ⟨1,by rintro _ ⟨n,rfl⟩; exact disorderedCenteredBornPair_le_one K g a b n⟩

def disorderedOffsetOfPair {L : ℕ} (x y : Fin L) : DisorderedSignedOffset :=
  (decide (x.val≤y.val),Nat.dist x.val y.val)

private theorem disorderedCenteredIndex_offset {L : ℕ} (x y : Fin L) (R : ℕ)
    (hL : L≤R) (h : (disorderedOffsetOfPair x y).2≤R) :
    (disorderedCenteredIndex R (disorderedOffsetOfPair x y) h).val=R-x.val+y.val := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases he : x.val≤y.val
  · simp only [disorderedCenteredIndex,disorderedOffsetOfPair,he,decide_true,ite_true,Nat.dist_eq_sub_of_le he]
    omega
  · have he' : y.val≤x.val := (le_of_not_ge he)
    simp only [disorderedCenteredIndex,disorderedOffsetOfPair,he,decide_false,Bool.false_eq_true,ite_false,
      Nat.dist_eq_sub_of_le_right he']
    omega

theorem disorderedBornPair_le_centered_limit (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (L : ℕ) (x y : Site L) :
    criticalBornCorrelation L .free K g x y≤
      disorderedCenteredBornPairLimit K g (disorderedOffsetOfPair x.1 y.1)
        (disorderedOffsetOfPair x.2 y.2) := by
  let a := disorderedOffsetOfPair x.1 y.1
  let b := disorderedOffsetOfPair x.2 y.2
  let R := disorderedCenteredPairRadius a b L
  have hR : L≤R := Nat.le_add_left ..
  have hfit₁ : R-x.1.val+L≤2*R+1 := by omega
  have hfit₂ : R-x.2.val+L≤2*R+1 := by omega
  let f := orderedOpenBoxSite (R-x.1.val) (R-x.2.val) hfit₁ hfit₂
  let e := orderedOpenBoxBond (R-x.1.val) (R-x.2.val) hfit₁ hfit₂
  have hx : f x=criticalBoxCenter R := by
    apply Prod.ext <;> apply Fin.ext
    · have h := x.1.isLt
      change R-x.1.val+x.1.val=R
      omega
    · have h := x.2.isLt
      change R-x.2.val+x.2.val=R
      omega
  have ha : a.2≤R := (le_max_left ..).trans (Nat.le_add_right ..)
  have hb : b.2≤R := (le_max_right ..).trans (Nat.le_add_right ..)
  have hy : f y=disorderedCenteredPairTarget a b L := by
    apply Prod.ext <;> apply Fin.ext
    · exact (disorderedCenteredIndex_offset x.1 y.1 R hR ha).symm
    · exact (disorderedCenteredIndex_offset x.2 y.2 R hR hb).symm
  have h := criticalBornCorrelation_le_of_bandGraph (embeddingComplementEquiv f)
    (embeddingComplementEquiv e)
    (orderedOpenBoxBond_incidence (R-x.1.val) (R-x.2.val) hfit₁ hfit₂) K g hK hg x y
  change _ ≤ criticalBornCorrelation (2*R+1) .free K g (f x) (f y) at h
  rw [hx,hy] at h
  exact h.trans (le_ciSup
    (f:=disorderedCenteredBornPair K g a b)
    ⟨1,by rintro _ ⟨n,rfl⟩; exact disorderedCenteredBornPair_le_one K g a b n⟩ L)

/-- A strictly spatial estimate on the actual centered free Born limit;
only the two integer spatial coordinates are tested. -/
def DisorderedCenteredSpatialDecay (K g C ξ : ℝ) : Prop :=
  ∀ a b : DisorderedSignedOffset,disorderedCenteredBornPairLimit K g a b≤
    C*Real.exp (-((a.2+b.2:ℕ):ℝ)/ξ)

theorem disorderedFreeSquareEqualTime_of_centeredSpatial (K g C ξ : ℝ)
    (hK : 0≤K) (hg : 0<g) (hS : DisorderedCenteredSpatialDecay K g C ξ) :
    DisorderedFreeSquareEqualTimeDecay K g C ξ := by
  intro L x y
  exact (disorderedBornPair_le_centered_limit K g hK hg L x y).trans
    (hS (disorderedOffsetOfPair x.1 y.1) (disorderedOffsetOfPair x.2 y.2))

theorem disorderedFreeSquareBG_of_centeredSpatial (K g C ξ : ℝ)
    (hK : 0≤K) (hg : 0<g) (hS : DisorderedCenteredSpatialDecay K g C ξ) :
    DisorderedFreeSquareBG K g (Real.exp (2*g)*C) ξ :=
  disorderedFreeSquareBG_of_equalTime K g C ξ hK hg
    (disorderedFreeSquareEqualTime_of_centeredSpatial K g C ξ hK hg hS)

end TFIMCKG
