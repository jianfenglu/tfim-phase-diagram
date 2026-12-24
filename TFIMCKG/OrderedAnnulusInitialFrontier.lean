module
public import TFIMCKG.OrderedAnnulusInitialCount

/-! Initial active-label mass is at most `(1+2g)` times the
number of frontier columns, uniformly in temporal discretization. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
variable {E V : Type*} [Fintype E] [Fintype V]

theorem orderedAnnulusInitialFrontier_card {M : ℕ} (s d : E → V) (a : GraphFKEdge V E M → Bool)
    (R Source Front : GraphFKVertex V M → Prop) (I : Finset V)
    (hCover : ∀ u, Front u → u.1 ∈ I) (hWhole : ∀ u ∈ I, ∀ t, R (u,t)) :
    (orderedAnnulusActiveLabels (graphFKSrc s) (graphFKDst d)
      (orderedAnnulusRegionMask (graphFKSrc s) (graphFKDst d) R a) Source Front).card ≤
      ∑ u ∈ I, (1+orderedAnnulusClockDeaths M u a) := by
  let w := orderedAnnulusRegionMask (graphFKSrc s) (graphFKDst d) R a
  let Q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) w
  let L (u : V) := (Finset.univ : Finset (Fin (M+1))).image (fun t => Quotient.mk Q (u,t))
  have hSub : orderedAnnulusActiveLabels (graphFKSrc s) (graphFKDst d) w Source Front ⊆ I.biUnion L := by
    intro q hq
    obtain ⟨x,y,hx,hy,hpath,hEq⟩ := (orderedAnnulusActiveLabels_mem _ _ _ _ _ _).mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨y.1,hCover y hy,Finset.mem_image.mpr ⟨y.2,Finset.mem_univ _,?_⟩⟩
    exact (Quotient.sound hpath).symm.trans hEq
  apply (Finset.card_le_card hSub).trans
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro u hu
  have hLoc (t : Fin (M+1)) : w (.inr (u,t)) = a (.inr (u,t)) := by
    unfold w orderedAnnulusRegionMask
    change (a (.inr (u,t)) && decide (R (u,t) ∧ R (u,t+1))) = _
    simp only [hWhole u hu t,hWhole u hu (t+1),and_self,decide_true,Bool.and_true]
  have hCount : orderedAnnulusClockDeaths M u w=orderedAnnulusClockDeaths M u a := by
    unfold orderedAnnulusClockDeaths
    congr 1
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hLoc]
  have h := orderedAnnulusClockLabels_le s d w u
  rw [hCount] at h
  exact h

theorem orderedAnnulusInitialFrontier_expected {M : ℕ} (s d : E → V) (J : E → ℝ)
    (g : ℝ) (hJ : ∀ e, 0≤J e) (hg : 0<g)
    (R Source Front : GraphFKVertex V M → Prop) (I : Finset V)
    (hCover : ∀ u, Front u → u.1 ∈ I) (hWhole : ∀ u ∈ I, ∀ t, R (u,t)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun a => (((orderedAnnulusActiveLabels (graphFKSrc s) (graphFKDst d)
      (orderedAnnulusRegionMask (graphFKSrc s) (graphFKDst d) R a) Source Front).card-1):ℕ)) ≤
      (I.card:ℝ)*(1+2*g) := by
  classical
  let k := graphFKCoupling (V:=V) M J g
  let src := graphFKSrc (M:=M) s
  let dst := graphFKDst (M:=M) d
  let W := fkFreeBondMarginal src dst k
  let Z := fkFreePartition src dst k
  let count (a : GraphFKEdge V E M → Bool) :=
    (orderedAnnulusActiveLabels src dst (orderedAnnulusRegionMask src dst R a) Source Front).card-1
  have hw := fkFreeBondMarginal_nonneg src dst k (graphFKCoupling_nonneg M J g hg hJ)
  have hZ : 0<Z := fkFreePartition_pos src dst k (graphFKCoupling_nonneg M J g hg hJ)
  unfold fkFreeAverage
  apply (div_le_iff₀ hZ).mpr
  calc
    _ = ∑ a,W a * (count a:ℝ) := by
      apply Finset.sum_congr
      · ext a
        simp
      · intro a _
        rfl
    _ ≤ ∑ a, W a * ∑ u ∈ I, (1+(orderedAnnulusClockDeaths M u a:ℝ)) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw a)
      exact_mod_cast (Nat.sub_le _ 1).trans (orderedAnnulusInitialFrontier_card s d a R Source Front I hCover hWhole)
    _ = ∑ u ∈ I, ∑ a, W a*(1+(orderedAnnulusClockDeaths M u a:ℝ)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _ ∈ I, (1+2*g)*Z := by
      apply Finset.sum_le_sum
      intro u _
      have h := orderedAnnulusClockDeaths_weighted M s d J g hJ hg u (fun _ => True) (by intro t a c; simp)
      simp only [if_true] at h
      have hz : orderedFKEventMass src dst k (fun _ => True) = Z := by simp [Z,W,orderedFKEventMass,fkFreePartition]
      rw [show orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (fun _ => True) =
        Z from hz] at h
      simp_rw [mul_add,mul_one]
      rw [Finset.sum_add_distrib]
      have hs : (∑ a,W a)=Z := by
        unfold Z fkFreePartition
        apply Finset.sum_congr
        · ext a
          simp
        · intro a _
          rfl
      rw [hs]
      linarith only [h]
    _ = _ := by simp [mul_assoc]

end TFIMCKG
