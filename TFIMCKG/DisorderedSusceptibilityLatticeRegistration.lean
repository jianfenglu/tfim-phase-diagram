module
public import TFIMCKG.DisorderedSimonSusceptibilityShell
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A literal signed-lattice registration of the centered free-square time
correlations. In particular zero has one representative. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

abbrev DisorderedLatticeOffset := ℤ × ℤ

def disorderedSusceptibilityOffset (R : ℕ) (y : Site (2*R+1)) : DisorderedLatticeOffset :=
  ((y.1.val : ℤ)-(R : ℤ),(y.2.val : ℤ)-(R : ℤ))

def disorderedSusceptibilityEmbedding (R : ℕ) : Site (2*R+1) ↪ DisorderedLatticeOffset :=
  ⟨disorderedSusceptibilityOffset R,by
    intro a b h
    apply Prod.ext <;> apply Fin.ext
    · have h₁ := congrArg Prod.fst h
      dsimp [disorderedSusceptibilityOffset] at h₁
      omega
    · have h₂ := congrArg Prod.snd h
      dsimp [disorderedSusceptibilityOffset] at h₂
      omega⟩

def disorderedSusceptibilityFits (R : ℕ) (z : DisorderedLatticeOffset) : Prop :=
  -(R : ℤ)≤z.1 ∧ z.1≤(R : ℤ) ∧ -(R : ℤ)≤z.2 ∧ z.2≤(R : ℤ)

theorem disorderedSusceptibilityOffset_fits (R : ℕ) (y : Site (2*R+1)) :
    disorderedSusceptibilityFits R (disorderedSusceptibilityEmbedding R y) := by
  have hy₁ := y.1.isLt
  have hy₂ := y.2.isLt
  change -(R : ℤ)≤(y.1.val : ℤ)-(R : ℤ) ∧ (y.1.val : ℤ)-(R : ℤ)≤(R : ℤ) ∧
    -(R : ℤ)≤(y.2.val : ℤ)-(R : ℤ) ∧ (y.2.val : ℤ)-(R : ℤ)≤(R : ℤ)
  omega

theorem disorderedSusceptibilityFits_mono {r R : ℕ} (hr : r≤R)
    {z : DisorderedLatticeOffset} (hz : disorderedSusceptibilityFits r z) :
    disorderedSusceptibilityFits R z := by
  unfold disorderedSusceptibilityFits at hz ⊢
  omega

def disorderedSusceptibilitySite (R : ℕ) (z : DisorderedLatticeOffset)
    (hz : disorderedSusceptibilityFits R z) : Site (2*R+1) :=
  (⟨((R : ℤ)+z.1).toNat,by unfold disorderedSusceptibilityFits at hz; omega⟩,
   ⟨((R : ℤ)+z.2).toNat,by unfold disorderedSusceptibilityFits at hz; omega⟩)

theorem disorderedSusceptibilityEmbedding_site (R : ℕ) (z : DisorderedLatticeOffset)
    (hz : disorderedSusceptibilityFits R z) :
    disorderedSusceptibilityEmbedding R (disorderedSusceptibilitySite R z hz)=z := by
  unfold disorderedSusceptibilityFits at hz
  apply Prod.ext
  · change (((R : ℤ)+z.1).toNat : ℤ) - (R : ℤ)=z.1
    omega
  · change (((R : ℤ)+z.2).toNat : ℤ) - (R : ℤ)=z.2
    omega

theorem disorderedSusceptibilitySite_embedding (R : ℕ) (y : Site (2*R+1)) :
    disorderedSusceptibilitySite R (disorderedSusceptibilityEmbedding R y)
      (disorderedSusceptibilityOffset_fits R y)=y :=
  (disorderedSusceptibilityEmbedding R).injective (disorderedSusceptibilityEmbedding_site ..)

theorem disorderedSusceptibilityEventualFit (z : DisorderedLatticeOffset) :
    ∀ᶠ R : ℕ in atTop,disorderedSusceptibilityFits R z := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (max z.1 (-z.1)) (max z.2 (-z.2)))
  have h₁ := (le_max_left z.1 (-z.1)).trans (le_max_left (max z.1 (-z.1)) (max z.2 (-z.2)))
  have h₂ := (le_max_right z.1 (-z.1)).trans (le_max_left (max z.1 (-z.1)) (max z.2 (-z.2)))
  have h₃ := (le_max_left z.2 (-z.2)).trans (le_max_right (max z.1 (-z.1)) (max z.2 (-z.2)))
  have h₄ := (le_max_right z.2 (-z.2)).trans (le_max_right (max z.1 (-z.1)) (max z.2 (-z.2)))
  refine (eventually_ge_atTop r).mono fun R hR=>disorderedSusceptibilityFits_mono hR ?_
  unfold disorderedSusceptibilityFits
  omega

theorem disorderedSusceptibilitySite_centered {r R : ℕ} (hr : r<R)
    (z : DisorderedLatticeOffset) (hz : disorderedSusceptibilityFits r z) :
    criticalCenteredEmbedding hr (disorderedSusceptibilitySite r z hz)=
      disorderedSusceptibilitySite R z (disorderedSusceptibilityFits_mono hr.le hz) := by
  have hz' := hz
  unfold disorderedSusceptibilityFits at hz'
  apply Prod.ext <;> apply Fin.ext
  · change R-r+((r : ℤ)+z.1).toNat=((R : ℤ)+z.1).toNat
    omega
  · change R-r+((r : ℤ)+z.2).toNat=((R : ℤ)+z.2).toNat
    omega

def disorderedEmbeddedTimeMean (K g : ℝ) (R : ℕ) (z : DisorderedLatticeOffset) : ℝ :=
  if hz : disorderedSusceptibilityFits R z then
    criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R)
      (disorderedSusceptibilitySite R z hz)
  else 0

theorem disorderedEmbeddedTimeMean_readout (K g : ℝ) (R : ℕ) (y : Site (2*R+1)) :
    disorderedEmbeddedTimeMean K g R (disorderedSusceptibilityEmbedding R y)=
      criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R) y := by
  rw [disorderedEmbeddedTimeMean,dite_eq_left (disorderedSusceptibilityOffset_fits R y),
    disorderedSusceptibilitySite_embedding]

theorem disorderedEmbeddedTimeMean_nonneg (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) (z : DisorderedLatticeOffset) : 0≤disorderedEmbeddedTimeMean K g R z := by
  unfold disorderedEmbeddedTimeMean
  split
  · exact criticalTimeMean_nonneg _ _ _ _ hK hg _ _
  · rfl

theorem disorderedEmbeddedTimeMean_mono (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (z : DisorderedLatticeOffset) : Monotone (fun R=>disorderedEmbeddedTimeMean K g R z) := by
  intro r R hr
  rcases hr.eq_or_lt with hr|hr
  · subst R
    exact le_rfl
  by_cases hz : disorderedSusceptibilityFits r z
  · have hc : criticalCenteredEmbedding hr (criticalBoxCenter r)=criticalBoxCenter R := by
      apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
    have h := criticalTimeMean_centered_mono hr K g hK hg (criticalBoxCenter r)
      (disorderedSusceptibilitySite r z hz)
    rw [hc,disorderedSusceptibilitySite_centered hr z hz] at h
    simpa only [disorderedEmbeddedTimeMean,dite_eq_left hz,
      dite_eq_left (disorderedSusceptibilityFits_mono hr.le hz)] using h
  · calc
      disorderedEmbeddedTimeMean K g r z = 0 := by simp only [disorderedEmbeddedTimeMean,dite_eq_right hz]
      _ ≤ disorderedEmbeddedTimeMean K g R z := disorderedEmbeddedTimeMean_nonneg K g hK hg R z

theorem disorderedSusceptibilityActual_sum_map (K g : ℝ) (R : ℕ) :
    (∑ z ∈ Finset.univ.map (disorderedSusceptibilityEmbedding R),
      disorderedEmbeddedTimeMean K g R z)=disorderedCenteredTimeSusceptibility K g R := by
  rw [Finset.sum_map]
  simp only [disorderedEmbeddedTimeMean_readout,disorderedCenteredTimeSusceptibility,
    criticalTimeSusceptibility]

theorem disorderedSusceptibilityFiniteSum_le (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) (s : Finset DisorderedLatticeOffset) :
    (∑ z∈s,disorderedEmbeddedTimeMean K g R z)≤disorderedCenteredTimeSusceptibility K g R := by
  let t := Finset.univ.map (disorderedSusceptibilityEmbedding R)
  calc
    _ = ∑ z ∈ s∩t,disorderedEmbeddedTimeMean K g R z := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro z hz hn
      have ht : z∉t := fun ht=>hn (Finset.mem_inter.mpr ⟨hz,ht⟩)
      have ho : ¬disorderedSusceptibilityFits R z := by
        intro ho
        exact ht (Finset.mem_map.mpr ⟨disorderedSusceptibilitySite R z ho,
          Finset.mem_univ _,disorderedSusceptibilityEmbedding_site R z ho⟩)
      rw [disorderedEmbeddedTimeMean,dite_eq_right ho]
    _ ≤ ∑ z∈t,disorderedEmbeddedTimeMean K g R z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun z _ _=>disorderedEmbeddedTimeMean_nonneg K g hK hg R z)
    _ = _ := disorderedSusceptibilityActual_sum_map K g R

end TFIMCKG
