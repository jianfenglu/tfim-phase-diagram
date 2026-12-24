module

public import TFIMCKG.NewResults.Annulus.Circuit
public import TFIMCKG.OrderedAnnulusEmbeddedRate

/-!
# Free FK probability of an odd physical walk

Appendix J.8, pp. 134–135, L5279–5283. A free FK twist ratio
counts the configurations admitting a compatible spin assignment.
Its complement counts odd closed walks exactly. On the four elbows
the latter probability is twice the odd fraction of the parity law.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- In a finite multigraph the probability of an odd closed walk is
the complement of the signed partition ratio. -/
theorem orderedFKWeightedEvent_odd_walk_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (s d : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (p : E → Bool) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) (fun U =>
      ∃ x, SignedWalk s d p U x x true) = 1 - signedRatio s d J p := by
  have he : (fun U => ∃ x, SignedWalk s d p U x x true) =
      (fun U => ¬ ∃ c, fkTwistCompatible s d p U c) :=
    funext fun U => propext (not_exists_fkTwistCompatible_iff_odd_walk s d p U).symm
  rw [he,orderedFKWeightedEvent_complement _ (fkFreePartition_pos s d J hJ).ne',
    orderedFKWeightedEvent_eq_average,signedRatio,exp_fieldLogZ_twist_sub_eq_fkFreeAverage]
  congr 2
  funext U
  by_cases h : ∃ c, fkTwistCompatible s d p U c <;> simp [h]

variable (a b M : ℕ) [NeZero (a+b+a)] {K g ρ : ℝ}

/-- A closed physical walk in the free ring, crossing joint three
an odd number of times. Only occupied active bonds may be traversed. -/
def elbowCircuit (U : ElbowEdge a b M → Bool) : Prop :=
  ∃ x, SignedWalk (elbowSrc a b M) (elbowDst a b M) (FourTiles.swap 3)
    (fun i => U i && decide (elbowActive a b M i)) x x true

theorem elbowCircuit.mono {U U' : ElbowEdge a b M → Bool}
    (h : elbowCircuit a b M U) (hu : U ≤ U') : elbowCircuit a b M U' := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx.mono fun i => Bool.le_iff_imp.mpr fun hi => ?_⟩
  obtain ⟨he,ha⟩ := Bool.and_eq_true_iff.mp hi
  exact Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp (hu i) he,ha⟩

/-- Spectator time circles cannot change a twist obstruction. -/
theorem elbowCircuit_iff_odd_walk {U : ElbowEdge a b M → Bool}
    (hs : ∀ i, U i = true → elbowWithTime a b M i) :
    elbowCircuit a b M U ↔ ∃ x,
      SignedWalk (elbowSrc a b M) (elbowDst a b M) (FourTiles.swap 3) U x x true := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx.mono fun _ => Bool.le_iff_imp.mpr fun h => (Bool.and_eq_true_iff.mp h).1⟩
  rw [exists_odd_walk_iff_cycle]
  rintro ⟨P,hle,hP,hq⟩
  exact elbowCircuit.mono a b M
    (exists_odd_elbow_walk a b M hP (fun i hi => hs i (Bool.le_iff_imp.mp (hle i) hi)) hq) hle

/-- The ordinary free FK law on all the labels of the four tiles. -/
def elbowFreeProbability (K g : ℝ) : ℝ :=
  orderedFKWeightedEvent (fkFreeBondMarginal (elbowSrc a b M)
    (elbowDst a b M) (elbowCoupling a b M K g)) (elbowCircuit a b M)

/-- Exact finite-mesh identity, including the original spectator time circles. -/
theorem elbowFreeProbability_eq (hK : 0 ≤ K) (hg : 0 < g) :
    elbowFreeProbability a b M K g = 2 * elbowOddProbability a b M K g := by
  let s := elbowSrc a b M
  let d := elbowDst a b M
  let J := elbowCoupling a b M K g
  trans orderedFKWeightedEvent (fkFreeBondMarginal s d J)
    (fun U => ∃ x, SignedWalk s d (FourTiles.swap 3) U x x true)
  · unfold elbowFreeProbability orderedFKWeightedEvent
    refine congrArg (· / _) (Finset.sum_congr rfl fun U _ => ?_)
    by_cases hu : fkFreeBondMarginal s d J U = 0
    · change (if elbowCircuit a b M U then fkFreeBondMarginal s d J U else 0) = _
      simp [hu]
    have hs (i) (hi : U i = true) : elbowWithTime a b M i := by
      by_contra hn
      exact fkFreeBondMarginal_active s d hu i hi (elbowCoupling_zero a b M K g i hn)
    rw [elbowCircuit_iff_odd_walk a b M hs]
  rw [orderedFKWeightedEvent_odd_walk_eq s d (elbowCoupling_nonneg a b M hK hg)]
  have he : elbowOddProbability a b M K g =
      (1 - signedRatio s d J (FourTiles.swap 3)) / 2 :=
    FourTiles.oddWeight_div (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (plusBottom a b M) (plusLeft a b M) (plusTileCoupling a b M K g) (plusJoint b M K) 3
  rw [he]
  ring

theorem elbowFreeProbability_ge (hK : 0 ≤ K) (hg : 0 < g)
    (hρ : ρ ≤ elbowOddProbability a b M K g) :
    2 * ρ ≤ elbowFreeProbability a b M K g := by
  rw [elbowFreeProbability_eq a b M hK hg]
  exact mul_le_mul_of_nonneg_left hρ zero_le_two

end TFIMCKG
