module
public import TFIMCKG.CriticalSimonLinearSusceptibility
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Finite infinite-volume susceptibility forces a strict actual
Simon–Lieb shell. The finite upper bound is on the integrated true
correlation, not a disguised pointwise exponential decay input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology Classical BigOperators

def disorderedCenteredTimeSusceptibility (K g : ℝ) (R : ℕ) : ℝ :=
  criticalTimeSusceptibility (2*R+1) .free K g (criticalBoxCenter R)

def DisorderedInfiniteSusceptibilityFinite (K g : ℝ) : Prop :=
  BddAbove (Set.range (disorderedCenteredTimeSusceptibility K g))

def disorderedInfiniteTimeSusceptibility (K g : ℝ) : ℝ :=
  ⨆ R : ℕ,disorderedCenteredTimeSusceptibility K g R

theorem disorderedCenteredTimeSusceptibility_mono (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    Monotone (disorderedCenteredTimeSusceptibility K g) := by
  intro r R hr
  rcases hr.eq_or_lt with hr|hr
  · subst R
    exact le_rfl
  let e := criticalCenteredEmbedding hr
  let f (y : Site (2*R+1)) := criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R) y
  have hc : e (criticalBoxCenter r)=criticalBoxCenter R := by
    apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
  change (∑ y : Site (2*r+1),criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) y)≤∑ y,f y
  calc
    _ ≤ ∑ y : Site (2*r+1), f (e y) := by
      apply Finset.sum_le_sum
      intro y _
      have h := criticalTimeMean_centered_mono hr K g hK hg (criticalBoxCenter r) y
      change _ ≤ criticalTimeMean (2*R+1) .free K g (e (criticalBoxCenter r)) (e y) at h
      rw [hc] at h
      exact h
    _ = ∑ y ∈ Finset.univ.map e,f y := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _=>
      criticalTimeMean_nonneg _ _ _ _ hK hg _ y)

theorem disorderedCenteredTimeSusceptibility_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (hχ : DisorderedInfiniteSusceptibilityFinite K g) :
    Tendsto (disorderedCenteredTimeSusceptibility K g) atTop
      (𝓝 (disorderedInfiniteTimeSusceptibility K g)) :=
  tendsto_atTop_ciSup (disorderedCenteredTimeSusceptibility_mono K g hK hg) hχ

/-- At most four exits are paid per vertex, and concentric shells are
disjoint after embedding in any larger actual free square. -/
theorem disordered_simon_exit_coeff_sum_le_susceptibility (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) :
    (∑ r ∈ Finset.range R,criticalTimeExitCoeff r K g)≤
      4*K*disorderedCenteredTimeSusceptibility K g R := by
  let f (y : Site (2*R+1)) := criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R) y
  let S (r : ℕ) := Finset.univ.filter (fun y : Site (2*R+1)=>criticalRadiusIndex R y=r)
  have hf (y : Site (2*R+1)) : 0≤f y := criticalTimeMean_nonneg _ _ _ _ hK hg _ _
  have hr (r : ℕ) (hrR : r<R) :
      criticalTimeExitCoeff r K g≤4*K*∑ y∈S r,f y := by
    have hc : criticalCenteredEmbedding hrR (criticalBoxCenter r)=criticalBoxCenter R := by
      apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
    unfold criticalTimeExitCoeff
    calc
      _ ≤ K*∑ e : CriticalSquareExit r,f (criticalCenteredEmbedding hrR (criticalExitInner r e)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro e _
        simpa only [f,←hc] using criticalTimeMean_centered_mono hrR K g hK hg
          (criticalBoxCenter r) (criticalExitInner r e)
      _ ≤ K*(4*∑ y∈S r,f y) := mul_le_mul_of_nonneg_left (criticalExitFace_sum_le hrR f hf) hK
      _ = _ := by ring
  have hs : (∑ r∈Finset.range R,∑ y∈S r,f y)≤∑ y,f y := by
    unfold S
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    by_cases he : criticalRadiusIndex R y∈Finset.range R
    · rw [Finset.sum_eq_single_of_mem (criticalRadiusIndex R y) he]
      · simp
      · intro r _ hne
        simp [hne.symm]
    · refine (Finset.sum_eq_zero (fun r hr=>?_)).le.trans (hf y)
      have hn : criticalRadiusIndex R y≠r := fun h=>he (h.symm ▸ hr)
      simp [hn]
  calc
    _ ≤ ∑ r∈Finset.range R,4*K*∑ y∈S r,f y :=
      Finset.sum_le_sum (fun r hrR=>hr r (Finset.mem_range.mp hrR))
    _ = 4*K*(∑ r∈Finset.range R,∑ y∈S r,f y) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem disordered_exists_strict_simon_shell_of_susceptibility (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (hχ : DisorderedInfiniteSusceptibilityFinite K g) :
    ∃ r : ℕ,criticalTimeExitCoeff r K g<1/2 := by
  obtain ⟨B,hB⟩ := hχ
  by_contra! he
  obtain ⟨R,hR⟩ := exists_nat_gt (8*K*B)
  have hbound : disorderedCenteredTimeSusceptibility K g R≤B := hB ⟨R,rfl⟩
  have hh : (R:ℝ)/2≤4*K*B := calc
    _ = ∑ r∈Finset.range R,(1/2:ℝ) := by simp [div_eq_mul_inv,nsmul_eq_mul]
    _ ≤ ∑ r∈Finset.range R,criticalTimeExitCoeff r K g :=
      Finset.sum_le_sum (fun r _=>he r)
    _ ≤ 4*K*disorderedCenteredTimeSusceptibility K g R :=
      disordered_simon_exit_coeff_sum_le_susceptibility K g hK hg R
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
  linarith only [hR,hh]

end TFIMCKG
