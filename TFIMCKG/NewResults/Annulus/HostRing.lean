module

public import TFIMCKG.NewResults.Annulus.Exterior
public import TFIMCKG.OrderedFKCutoffAdapted

/-!
# The FK trial on the actual host annulus

Appendix J.8, p. 134, L5279. Cut all exterior couplings to zero to
measure the free odd-walk probability. The finite conditional comparison
then gives a uniform lower bound for every event that reads only exterior
bonds in the uncut host. This includes conditioning on a complete exterior
status. The statement with unnormalized masses also covers null events.
-/

public section
namespace TFIMCKG
open scoped Classical

section Region
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (s d : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (S : Set V) (p : E → Bool)
  (D : Set E) (hD : ∀ e, e ∈ D ↔ s e ∈ S ∧ d e ∈ S)

include hD in
omit [DecidableEq V] in
theorem shellOdd_eventSupport :
    orderedFKEventSupport (Finset.univ.filter (· ∈ D)) (shellOdd s d S p) := by
  intro i hi U b
  have hm : orderedAnnulusRegionMask s d S (Function.update U i b) =
      orderedAnnulusRegionMask s d S U := by
    funext e
    by_cases he : e = i
    · subst e
      have hn : ¬ (s i ∈ S ∧ d i ∈ S) :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hD i).mpr h⟩)
      change ¬ (S (s i) ∧ S (d i)) at hn
      simp only [orderedAnnulusRegionMask,decide_eq_false hn,Bool.and_false]
    simp only [orderedAnnulusRegionMask,Function.update_of_ne he]
  rw [shellOdd_iff_odd_walk,shellOdd_iff_odd_walk,hm]

include hJ hD in
/-- At zero exterior coupling, every positive-mass mask has all of
its open bonds in the region. -/
theorem shellOdd_free_eq :
    let L (e : E) := if e ∈ D then J e else 0
    orderedFKWeightedEvent (fkFreeBondMarginal s d L) (shellOdd s d S p) =
      1 - signedRatio s d L p := by
  intro L
  have hL : 0 ≤ L := fun e => ite_nonneg (hJ e) le_rfl
  rw [← orderedFKWeightedEvent_odd_walk_eq s d hL p]
  unfold orderedFKWeightedEvent
  refine congrArg (· / _) (Finset.sum_congr rfl fun U _ => ?_)
  by_cases hu : fkFreeBondMarginal s d L U = 0
  · simp [hu]
  have hm : orderedAnnulusRegionMask s d S U = U := by
    funext e
    by_cases he : U e = true
    · have hd : e ∈ D := by
        by_contra hn
        exact fkFreeBondMarginal_active s d hu e he (ite_eq_right hn)
      have ht : S (s e) ∧ S (d e) := (hD e).mp hd
      simp only [orderedAnnulusRegionMask,decide_eq_true ht,Bool.and_true]
    simp [orderedAnnulusRegionMask,Bool.eq_false_iff.mpr he]
  have h := shellOdd_iff_odd_walk s d p U S
  rw [hm] at h
  by_cases hs : shellOdd s d S p U
  · simp [hs,h.mp hs]
  simp [hs,mt h.mpr hs]

include hJ hD in
/-- Transfer the free probability to the full finite graph for every
exterior event, without dividing by a possibly vanishing mass. -/
theorem orderedFKUniformTrial_shellOdd {r : ℝ}
    (hr : signedRatio s d (fun e => if e ∈ D then J e else 0) p ≤ 1 - r) :
    orderedFKUniformTrial s d J (Finset.univ.filter (· ∈ D)) (shellOdd s d S p) r := by
  refine orderedFKUniformTrial_of_cutoff_support s d J hJ _ _
    (shellOdd_eventSupport s d S p D hD) (fun _ _ h h' => h'.mono h) r ?_
  have hc : orderedFKStrengthCut (Finset.univ.filter (· ∈ D)) J =
      (fun e => if e ∈ D then J e else 0) := by
    funext e
    simp [orderedFKStrengthCut]
  rw [hc,shellOdd_free_eq s d hJ S p D hD]
  exact le_sub_comm.mp hr

end Region

variable (a b M : ℕ) [NeZero (a+b+a)] {w n : ℕ} [NeZero w] [NeZero n]
  (z : CylinderVertex w n) {K g : ℝ}

/-- In the full homogeneous torus, condition on arbitrary information
outside the physical annulus. The exact free elbow probability is
a lower bound. The event is the one in `shellOdd_iff_annular_walk`. -/
theorem elbowFreeProbability_uniform_trial (hK : 0 ≤ K) (hg : 0 < g)
    (ha : 1 ≤ a) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n) :
    orderedFKUniformTrial (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
      (Finset.univ.filter (· ∈ ringEdges M z a (a+b+a)))
      (shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (Prod.fst ⁻¹' (centeredBox z (a+b+a) \ centeredBox z a)) (spatialSeam (radialCut z)))
      (elbowFreeProbability a b M K g) := by
  rw [elbowFreeProbability_eq a b M hK hg]
  have hb := shellBias_of_elbowOdd a b M z hK hg ha hw hn
    (ρ := elbowOddProbability a b M K g) le_rfl
  unfold ShellBias at hb
  refine orderedFKUniformTrial_shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (J := graphFKCoupling M (cylinderCoupling K K K) g)
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
    (Prod.fst ⁻¹' (centeredBox z (a+b+a) \ centeredBox z a)) (spatialSeam (radialCut z))
    (ringEdges M z a (a+b+a)) (fun _ => Iff.rfl) ?_
  exact hb

end TFIMCKG
