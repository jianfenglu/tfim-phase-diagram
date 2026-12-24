module

public import TFIMCKG.NewResults.Skeleton.Size
public import TFIMCKG.NewResults.Skeleton.Delete

/-!
# Averaging over deletions

For each of N cuts we separately bound the expected number of
components missing it by the mean size in the cut graph. In (J.8)
all N cut graphs have a common sign ratio, by translation.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem mean_sum_members {X : Type} [Fintype X] [DecidableEq X]
    (μ : Finset X → ℝ) (f : X → ℝ) :
    ∑ T, μ T * (∑ x ∈ T, f x) =
    ∑ x, orderedMeasuredEventMass μ (fun T => x ∈ T) * f x := by
  simp only [orderedMeasuredEventMass,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.mul_sum]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [inst : DecidableEq E]
  (s d : E → V) {J : E → ℝ} (p : E → Bool)

def avoidsCut (u P : E → Bool) : Prop := ∀ e, P e = true → u e = false

theorem skeletonMass_avoidsCut (hJ : 0 ≤ J) (u : E → Bool) :
    let J' := fun e => if u e then 0 else J e
    let D := signedRatio s d J' p
    ∑ T, skeletonMass s d J p T * (∑ P ∈ T, if avoidsCut u P then (1:ℝ) else 0) ≤
      2 * (1-D) / D := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  intro J' D
  have hJ' : 0 ≤ J' := fun e => ite_nonneg le_rfl (hJ e)
  have hle : J' ≤ J := fun e => by
    simp only [J']
    split
    · exact hJ e
    · exact le_rfl
  refine le_trans ?_ (skeletonMass_mean_le s d p hJ')
  have he : ∀ T : Finset (E → Bool), (T.card : ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
  simp_rw [he,mean_sum_members]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [mul_one]
  split
  next ha =>
    rw [mul_one]
    exact skeletonMass_mem_mono s d hJ' hle p P (fun e he => by simp [J',ha e he])
  rw [mul_zero]
  exact orderedMeasuredEventMass_nonneg _ (skeletonMass_nonneg _ _ _ _ hJ') _

def missedCuts {N : ℕ} (cuts : Fin N → E → Bool) (P : E → Bool) : ℕ :=
  (Finset.univ.filter fun i => avoidsCut (cuts i) P).card

theorem skeletonMass_missedCuts {N : ℕ} (hN : 0 < N) (hJ : 0 ≤ J)
    (cuts : Fin N → E → Bool) {D : ℝ}
    (hD : ∀ i, signedRatio s d (fun e => if cuts i e then 0 else J e) p = D) :
    ∑ T, skeletonMass s d J p T * (∑ P ∈ T, (missedCuts cuts P : ℝ) / N) ≤
      2 * (1-D) / D := by
  have he (P : E → Bool) : (missedCuts cuts P : ℝ) =
      ∑ i, if avoidsCut (cuts i) P then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [missedCuts]
  have hs (i : Fin N) := skeletonMass_avoidsCut s d p hJ (cuts i)
  dsimp only at hs
  simp_rw [hD] at hs
  simp_rw [he, ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity),mul_comm]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm (s := T),Finset.mul_sum]

theorem orderedMeasuredEventMass_large_member {X : Type} [Fintype X] [DecidableEq X]
    {μ : Finset X → ℝ} (hμ : ∀ T, 0 ≤ μ T)
    {f : X → ℝ} (hf : ∀ P, 0 ≤ f P) {δ : ℝ} (hδ : 0 < δ) :
    orderedMeasuredEventMass μ (fun T => ∃ P ∈ T, δ ≤ f P) ≤
      (∑ T, μ T * (∑ P ∈ T, f P)) / δ := by
  rw [le_div_iff₀ hδ,orderedMeasuredEventMass,Finset.sum_mul]
  refine Finset.sum_le_sum fun T _ => ?_
  split
  next he =>
    obtain ⟨P,hP,hle⟩ := he
    exact mul_le_mul_of_nonneg_left (hle.trans
      (Finset.single_le_sum (fun x _ => hf x) hP)) (hμ T)
  rw [zero_mul]
  exact mul_nonneg (hμ T) (Finset.sum_nonneg fun x _ => hf x)

theorem skeletonMass_missedCuts_tail {N : ℕ} (hN : 0 < N) (hJ : 0 ≤ J)
    (cuts : Fin N → E → Bool) {D : ℝ}
    (hD : ∀ i, signedRatio s d (fun e => if cuts i e then 0 else J e) p = D)
    {δ : ℝ} (hδ : 0 < δ) :
    orderedMeasuredEventMass (skeletonMass s d J p)
      (fun T => ∃ P ∈ T, δ ≤ (missedCuts cuts P : ℝ) / N) ≤
      2 * (1-D) / D / δ := by
  refine le_trans (orderedMeasuredEventMass_large_member
    (skeletonMass_nonneg _ _ _ _ hJ) (fun _ => by positivity) hδ) ?_
  exact div_le_div_of_nonneg_right (skeletonMass_missedCuts s d p hN hJ cuts hD) hδ.le

end TFIMCKG
