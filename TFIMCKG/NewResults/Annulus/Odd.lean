module

public import TFIMCKG.NewResults.Annulus.Walk
public import TFIMCKG.NewResults.Annulus.Bias
public import TFIMCKG.OrderedAnnulusFirstHit
import TFIMCKG.NewResults.Charge.Detect
import TFIMCKG.NewResults.Charge.Peel

/-!
# An odd closed walk on the active elbow bonds

Appendix J.8.1, pp. 134–135, L5279–5283. The parity graph may
include time circles at isolated sites outside the plus shapes.
Extend a putative compatible coloring by a constant there. This
removes those circles without admitting exterior edges in a walk.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

section Finite
variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (p U : E → Bool)

/-- Detect an odd walk by any even subgraph in the occupied support. -/
theorem exists_odd_walk_iff_cycle :
    (∃ x, SignedWalk s d p U x x true) ↔
      ∃ P : E → Bool, P ≤ U ∧ binaryIncidence s d (binaryBit ∘ P) = 0 ∧
        seamCharge P p ≠ 0 := by
  rw [← not_exists_fkTwistCompatible_iff_odd_walk, fkTwistCompatible_iff_cycle]
  push Not
  exact exists_congr fun _ => and_left_comm

/-- The binary shell event is precisely an odd closed physical walk
using the occupied edges with both endpoints in the shell. -/
theorem shellOdd_iff_odd_walk (S : Set V) :
    shellOdd s d S p U ↔
      ∃ x, SignedWalk s d p (orderedAnnulusRegionMask s d S U) x x true := by
  rw [exists_odd_walk_iff_cycle]
  constructor
  · rintro ⟨P,hle,hP,hS,hp⟩
    refine ⟨P,fun e => Bool.le_iff_imp.mpr fun he => ?_,hP,hp⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp (hle e) he,decide_eq_true (hS e he)⟩
  rintro ⟨P,hle,hP,hp⟩
  have h (e) (he : P e = true) := Bool.and_eq_true_iff.mp (Bool.le_iff_imp.mp (hle e) he)
  exact ⟨P,fun e => Bool.le_iff_imp.mpr fun he => (h e he).1,hP,
    fun e he => of_decide_eq_true (h e he).2,hp⟩

omit [Fintype V] in
theorem shellOdd.mono {s d : E → V} {p U U' : E → Bool} {S : Set V}
    (h : shellOdd s d S p U) (hu : U ≤ U') : shellOdd s d S p U' := by
  obtain ⟨P,hle,hP,hS,hp⟩ := h
  exact ⟨P,hle.trans hu,hP,hS,hp⟩

end Finite

/-- The chosen joint can be changed to the one met by the positive
horizontal radial cut. This uses neutrality of the entire graph. -/
theorem FourTiles.seamCharge_swap_eq {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {s d : E → V} {p q : I → V} {P : FourEdges E I → Bool}
    (hP : binaryIncidence (src s q) (dst d p) (binaryBit ∘ P) = 0) (i j : Fin 4) :
    seamCharge P (swap i) = seamCharge P (swap j) := by
  obtain ⟨⟨X,R⟩,rfl⟩ := join.surjective P
  rw [seamCharge_join, seamCharge_join]
  exact joint_parity s d p q hP i j

variable (a b M : ℕ) [NeZero (a+b+a)] {P : ElbowEdge a b M → Bool}

/-- An odd joint in a neutral configuration forces a closed walk
crossing joint three an odd number of times, using only occupied
physical bonds of the four plus tiles and their joints. -/
theorem exists_odd_elbow_walk
    (hP : binaryIncidence (elbowSrc a b M) (elbowDst a b M) (binaryBit ∘ P) = 0)
    (hs : ∀ i, P i = true → elbowWithTime a b M i)
    {j : Fin 4} (ho : seamCharge P (FourTiles.swap j) ≠ 0) :
    ∃ x, SignedWalk (elbowSrc a b M) (elbowDst a b M) (FourTiles.swap 3)
      (fun i => P i && decide (elbowActive a b M i)) x x true := by
  rw [FourTiles.seamCharge_swap_eq hP j 3] at ho
  rw [← not_exists_fkTwistCompatible_iff_odd_walk]
  rintro ⟨c,hc⟩
  let f := fun v : Fin 4 × GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M =>
    if plusSite a b v.2.1 then c v else false
  have hf : fkTwistCompatible (elbowSrc a b M) (elbowDst a b M) (FourTiles.swap 3) P f := by
    intro i hi
    by_cases ha : elbowActive a b M i
    · obtain ⟨hx,hy⟩ := elbowActive_sites a b M i ha
      dsimp only [f]
      rw [ite_eq_left hx,ite_eq_left hy]
      exact hc i (Bool.and_eq_true_iff.mpr ⟨hi,decide_eq_true ha⟩)
    obtain ⟨k,⟨v,t⟩,rfl⟩ := (hs i hi).resolve_left ha
    change ¬ plusSite a b v at ha
    change (if plusSite a b v then _ else false) = ((if plusSite a b v then _ else false) ^^ false)
    rw [ite_eq_right ha,ite_eq_right ha,Bool.xor_false]
  exact ho ((fkTwistCompatible_iff_cycle _ _ _ _).mp ⟨f,hf⟩ P hP le_rfl)

/-- Nonzero neutral mass supplies both the incidence and the support
conditions, including the possible spectator time edges. -/
theorem elbow_cycle_support {K g : ℝ}
    (hP : cycleMass (elbowSrc a b M) (elbowDst a b M) (elbowCoupling a b M K g) P ≠ 0) :
    binaryIncidence (elbowSrc a b M) (elbowDst a b M) (binaryBit ∘ P) = 0 ∧
      ∀ i, P i = true → elbowWithTime a b M i := by
  refine ⟨by_contra fun h => hP (ite_eq_right h),fun i hi => ?_⟩
  by_contra hn
  exact coupling_ne_zero_of_cycleMass_ne_zero _ _ _ _ hP hi (elbowCoupling_zero a b M K g i hn)

end TFIMCKG
