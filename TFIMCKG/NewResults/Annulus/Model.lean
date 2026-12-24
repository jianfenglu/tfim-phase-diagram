module

public import TFIMCKG.NewResults.Annulus.Active
public import TFIMCKG.NewResults.Annulus.Layout

/-!
# Active elbow bonds and the radial sign

Appendix J.6.2 and J.8.1. Keep just the four plus shapes for the
radial comparison. The elbow probability is the unsigned mass of the
odd sector on joint three divided by the full elbow mass.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open FourTiles
open scoped Classical

variable (a b M : ℕ) [NeZero (a+b+a)]

abbrev elbowSrc := FourTiles.src (graphFKSrc cylinderSrc) (plusLeft a b M)
  (E := CylinderMeshEdge (a+b+a) (a+b+a) M)

abbrev elbowDst := FourTiles.dst (graphFKDst cylinderDst) (plusBottom a b M)
  (E := CylinderMeshEdge (a+b+a) (a+b+a) M)

abbrev elbowCoupling (K g : ℝ) := coupling (plusTileCoupling a b M K g) (plusJoint b M K)

def elbowOddProbability (K g : ℝ) :=
  plusOdd a b M K g false / plusTotal a b M K g false

omit [NeZero (a+b+a)] in
theorem elbowCoupling_nonneg {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) :
    0 ≤ elbowCoupling a b M K g :=
  coupling_nonneg (plusTileCoupling_nonneg a b M hK hg) (plusJoint_nonneg b M hK)

omit [NeZero (a+b+a)] in
theorem plusSpatialCoupling_active (K : ℝ) (e : CylinderEdge (a+b+a) (a+b+a)) :
    plusSpatialCoupling a b K e = if plusSpatialCoupling a b 1 e ≠ 0 then K else 0 := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;>
    simp only [plusSpatialCoupling,cylinderCoupling,axialCoupling] <;>
    split_ifs <;> simp_all

theorem elbowActive_sites (i : ElbowEdge a b M) (hi : elbowActive a b M i) :
    plusSite a b ((elbowSrc a b M i).2.1) ∧ plusSite a b ((elbowDst a b M i).2.1) := by
  rcases i with ⟨j,⟨e,t⟩|⟨v,t⟩⟩|⟨j,u⟩
  · change plusSpatialCoupling a b 1 e ≠ 0 at hi
    by_contra h
    exact hi (ite_eq_right h)
  · exact ⟨hi,hi⟩
  exact ⟨plusSite_left a b M u,plusSite_bottom a b M u⟩

theorem elbowOddProbability_eq (K g : ℝ) :
    elbowOddProbability a b M K g =
      (1 - signedRatio (elbowSrc a b M) (elbowDst a b M)
        (fun i => if elbowActive a b M i then elbowCoupling a b M K g i else 0)
        (swap 3)) / 2 := by
  have h := oddWeight_div (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusTileCoupling a b M K g) (plusJoint b M K) 3
  refine h.trans ?_
  have he := signedRatio_ignore_spectators (elbowSrc a b M) (elbowDst a b M)
    (elbowCoupling a b M K g) (swap 3) (fun x => plusSite a b x.2.1) (elbowActive a b M)
  refine congrArg (fun t : ℝ => (1-t)/2) (he ?_)
  intro i hi
  by_cases hh : elbowActive a b M i
  · rw [ite_eq_left hh]
    exact elbowActive_sites a b M i hh
  rw [ite_eq_right hh]
  rcases i with ⟨j,⟨e,t⟩|⟨v,t⟩⟩|⟨j,u⟩
  · exfalso
    apply hi
    change plusSpatialCoupling a b K e / ((M+1:ℕ):ℝ) = 0
    change ¬ plusSpatialCoupling a b 1 e ≠ 0 at hh
    rw [plusSpatialCoupling_active,ite_eq_right hh,zero_div]
  · exact ⟨hh,hh,rfl⟩
  exact (hh trivial).elim

end TFIMCKG
