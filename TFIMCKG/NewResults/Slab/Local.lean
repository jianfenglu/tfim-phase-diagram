module

public import TFIMCKG.NewResults.Slab.Scale
public import TFIMCKG.NewResults.Slab.Response

/-!
# A two-column comparison sufficient for the spatial derivative

Fix ordered contacts a,b on the two columns. We compare the weight of
their prescribed opposite colors with the total weight of two matching
internal connections to targets on the selected half of the time circle.
The input here concerns only the two isolated columns.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M r : ℕ} {b : Boundary} {i j : Site L} {K g D : ℝ}
  {u : Fin (M+1) → ℝ}

/-- The spatial edge may have either of the two possible orientations. -/
def SlabEnds (e : ↥(bonds L b)) (i j : Site L) : Prop :=
  ((fkSpatialEdgePair e).1 = i ∧ (fkSpatialEdgePair e).2 = j) ∨
    ((fkSpatialEdgePair e).1 = j ∧ (fkSpatialEdgePair e).2 = i)

theorem SlabEnds.symm {e : ↥(bonds L b)} (h : SlabEnds e i j) : SlabEnds e j i := Or.symm h

/-- Total over the selected times of the two permitted matchings
restricted to the pair of columns. -/
def slabLocalSum (i j : Site L) (J : FKTrotterEdge L M b → ℝ) (T : Finset (Fin (M+1)))
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M) : ℝ :=
  ∑ t ∈ T, replicaMatch fkTrotterSrc fkTrotterDst
    (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j)ᶜ J)
    c h a z (i,t) (j,t)

theorem slabLocalSum_nonneg (i j : Site L) {J : FKTrotterEdge L M b → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (T : Finset (Fin (M+1))) (c : SpinConfig (FKTrotterVertex L M))
    (h : Bool) (a z : FKTrotterVertex L M) : 0 ≤ slabLocalSum i j J T c h a z :=
  Finset.sum_nonneg fun _ _ => replicaMatch_nonneg _ _
    (simonInsideWeight_nonneg _ _ _ hJ) _ _ _ _ _ _

/-- Local comparison after summing the two color traces but before
integrating exterior colors or terminal contacts. -/
def SlabLocalEstimate (i j : Site L) (J : FKTrotterEdge L M b → ℝ) (T : Finset (Fin (M+1)))
    (q D : ℝ) : Prop :=
  ∀ (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M),
    a ∉ slabExterior i j → z ∉ slabExterior i j →
    (↑(M+1 : ℕ) : ℝ) * (∑ p : SlabTraces M, slabTraceMass q p *
      (if slabPaint i j c p a = h ∧ slabPaint i j c p z = !h then 1 else 0)) ≤
    D * ∑ p : SlabTraces M, slabTraceMass q p * slabLocalSum i j J T (slabPaint i j c p) h a z

def SlabLocalBound (K g : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (L M r : ℕ), 0 < r → M+1 = 8*r → ∀ (b : Boundary)
    (u : Fin (M+1) → ℝ), (∀ t, u t ∈ Set.Icc (K/2) K) →
    ∀ (T : Finset (Fin (M+1))), 4*r ≤ T.card →
    ∀ (e : ↥(bonds L b)) (i j : Site L), SlabEnds e i j → i ≠ j →
      SlabLocalEstimate i j (slabCycleCoupling (b := b) g u) T (slabJumpRate M g) D

end TFIMCKG
