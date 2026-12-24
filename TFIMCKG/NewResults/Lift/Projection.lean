module

public import TFIMCKG.NewResults.Currents.Contact
public import TFIMCKG.NewResults.Lift.Primitive

/-!
# Projecting a consistent sheet label from the physical mesh

Appendix J.10.1, p. 144, L5480–5482. A sheet label depending only
on the spatial vertex descends through cancellation of repeated edges.
-/

public section

namespace TFIMCKG.SpatialGrid

variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {M : ℕ}
    {G : SpatialGrid R} {p q : R ⊕ R → Bool}

/-- A physical cycle whose sheet labeling descends to the rods cannot
have lifted class (1, 0). The number of time slices is arbitrary. -/
theorem Periods.liftBit_eq_zero (hp : G.Periods p q) (hi : G.IntFlat p)
    {P : GraphFKEdge R (R ⊕ R) M → Bool}
    (hP : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ P) = 0)
    (hq : seamCharge P (spatialSeam q) = 0) {c : R → Bool}
    (hc : fkTwistCompatible (graphFKSrc src) (graphFKDst G.dst)
      (spatialSeam p) P (fun v => c v.1)) :
    liftBit (graphFKSrc src) (graphFKDst G.dst) (spatialSeam p) P P = 0 := by
  have hD : binaryIncidence src G.dst (spatialParity P) = 0 := by
    rw [binaryIncidence_spatialParity, hP, map_zero]
  have hp₀ : flux (spatialParity P) p = 0 := by
    rw [flux_spatialParity]
    exact (fkTwistCompatible_iff_cycle _ _ P _).mp ⟨_, hc⟩ P hP le_rfl
  have hq₀ := (flux_spatialParity P q).trans hq
  have hd (e) (he : spatialParity P e ≠ 0) : c (src e) = (c (G.dst e) ^^ p e) := by
    obtain ⟨t, ht⟩ := exists_time_of_spatialParity_ne_zero he
    exact hc (.inl (e, t)) ht
  have hs := hp.flux_liftedSeam_eq_zero hi hD hp₀ hq₀ hd
  rw [flux_spatialParity] at hs
  rw [liftBit_eq _ _ _ hP le_rfl hc]
  have he : liftedSeam (graphFKSrc src) (spatialSeam p) (fun v => c v.1) =
      (spatialSeam (M := M) (liftedSeam src p c)) := by
    funext e
    rcases e with ⟨e, t⟩ | v <;> rfl
  rw [he]
  exact hs

end TFIMCKG.SpatialGrid
