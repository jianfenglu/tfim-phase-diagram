module

public import TFIMCKG.NewResults.Annulus.Place

/-!
# From elbow parity to the free annular bias

Appendix J.8, L5279–5286 and J.9.4. The donor may contain extra
bonds in the annulus. Every marked joint has the physical radial sign
and the two time labels at a two-level rod remain distinct.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {w n : ℕ} (a b M : ℕ) (z : CylinderVertex w n) (K g : ℝ)

def elbowWithTime (i : ElbowEdge a b M) : Prop :=
  elbowActive a b M i ∨ ∃ j v, i = .inl (j,.inr v)

theorem elbowCoupling_zero (i : ElbowEdge a b M) (hi : ¬ elbowWithTime a b M i) :
    elbowCoupling a b M K g i = 0 := by
  rcases i with ⟨j,⟨e,t⟩|⟨v,t⟩⟩|⟨j,u⟩
  · change plusSpatialCoupling a b K e / ((M+1:ℕ):ℝ) = 0
    rw [plusSpatialCoupling_active,ite_eq_right (fun h : plusSpatialCoupling a b 1 e ≠ 0 => hi (Or.inl h)),zero_div]
  · exact (hi (Or.inr ⟨j,_,rfl⟩)).elim
  exact (hi (Or.inl trivial)).elim

theorem elbowCoupling_eq [NeZero w] [NeZero n] (i : ElbowEdge a b M) (hi : elbowWithTime a b M i) :
    elbowCoupling a b M K g i =
      graphFKCoupling M (cylinderCoupling K K K) g (elbowEdge a b M z i) := by
  have hu (e : CylinderEdge w n) : cylinderCoupling K K K e = K := by
    rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [cylinderCoupling,axialCoupling]
  rcases i with ⟨j,⟨e,t⟩|⟨v,t⟩⟩|⟨j,i,t⟩
  · have he : plusSpatialCoupling a b 1 e ≠ 0 := by
      rcases hi with h|⟨_,_,h⟩
      · exact h
      cases h
    obtain ⟨u,ht⟩ := elbowEdge_spatial a b M z j e t
    rw [ht,graphFKCoupling,hu]
    change plusSpatialCoupling a b K e / ((M+1:ℕ):ℝ) = _
    rw [plusSpatialCoupling_active,ite_eq_left he]
  · rfl
  obtain ⟨u,ht⟩ := elbowEdge_joint a b M z j i t
  rw [ht,graphFKCoupling,hu]
  rfl

variable [NeZero w] [NeZero n]

/-- All edges internal to this annulus, with their original labels. -/
def ringEdges (r s : ℕ) : Set (CylinderMeshEdge w n M) :=
  {e | (graphFKSrc cylinderSrc e).1 ∈ centeredBox z s \ centeredBox z r ∧
       (graphFKDst cylinderDst e).1 ∈ centeredBox z s \ centeredBox z r}

variable [NeZero (a+b+a)] {K g ρ : ℝ}

theorem shellBias_of_elbowOdd (hK : 0 ≤ K) (hg : 0 < g)
    (ha : 1 ≤ a) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)
    (hρ : ρ ≤ elbowOddProbability a b M K g) :
    ShellBias K g ρ z (ringEdges M z a (a+b+a)) := by
  let D := ringEdges M z a (a+b+a)
  let J (e : CylinderMeshEdge w n M) := if e ∈ D then
      graphFKCoupling M (cylinderCoupling K K K) g e else 0
  have hJ : 0 ≤ J := by
    intro e
    exact ite_nonneg (graphFKCoupling_nonneg M _ g hg
      (cylinderCoupling_nonneg hK hK hK) e) le_rfl
  have heb (i : ElbowEdge a b M) (hi : elbowActive a b M i) :
      elbowCoupling a b M K g i ≤ J (elbowEdge a b M z i) := by
    have hm : elbowEdge a b M z i ∈ D := elbowEdge_mem a b M z ha hw hn i hi
    exact le_of_eq ((elbowCoupling_eq a b M z K g i (Or.inl hi)).trans
      (ite_eq_left hm).symm)
  have h := signedRatio_active_le (elbowSrc a b M) (elbowDst a b M)
    (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (elbowVertex a b M z hw hn) (elbowEdge a b M z) (elbowActive a b M)
    (elbowEdge_injOn a b M z hw hn) (elbowCoupling_nonneg a b M hK hg) hJ heb
    (FourTiles.swap 3) (spatialSeam (radialCut z)) (elbowEdge_endpoints a b M z hw hn)
  rw [elbowOddProbability_eq] at hρ
  exact h.trans (by linarith only [hρ])

def AnnularOddBound (K g : ℝ) : Prop :=
  ∃ T : ℕ, 2 ≤ T ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
      ρ ≤ elbowOddProbability (T*b) b M K g

end TFIMCKG
