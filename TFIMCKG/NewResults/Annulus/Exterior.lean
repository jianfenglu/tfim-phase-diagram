module

public import TFIMCKG.NewResults.Annulus.Host
public import TFIMCKG.OrderedDomainWireSlice

/-!
# Arbitrary boundary identifications for the elbow donor

Appendix J.8, p. 134, L5279. Any finite collection of forced
identifications can be implemented by freezing extra edges open.
These edges change the distribution of the original bonds, while
the physical circuit test still ignores all of them.
-/

public section
namespace TFIMCKG
open scoped Classical

variable (a b M : ℕ) [NeZero (a+b+a)] {K g : ℝ}

/-- Uniform over all choices of wiring edges. Strict positivity is
required only for couplings of the bonds frozen open. -/
theorem elbowFreeProbability_le_wired {G : Type} [Fintype G]
    (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → ElbowVertex a b M) (L : G → ℝ) (hL : ∀ i, 0 < L i) :
    elbowFreeProbability a b M K g ≤
      orderedFKWireSliceAverage (Sum.elim (elbowSrc a b M) s) (Sum.elim (elbowDst a b M) d)
        (Sum.elim (elbowCoupling a b M K g) L) (fun U => if elbowCircuit a b M U then 1 else 0) := by
  let S := Sum.elim (elbowSrc a b M) s
  let D := Sum.elim (elbowDst a b M) d
  let J := Sum.elim (elbowCoupling a b M K g) L
  have hJ : 0 ≤ J := by
    rintro (i|i)
    · exact elbowCoupling_nonneg a b M hK hg i
    exact (hL i).le
  have h := elbowFreeProbability_le_exterior a b M (K := K) (g := g) S D J hJ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => true)
    (by convert orderedFKWireSliceAllOpen_pos S D J hJ hL using 2)
  exact h.trans_eq (orderedFKWeightedEvent_eq_slice S D J (fun _ => true) (elbowCircuit a b M))

/-- The setoid can be any prescribed partition of the vertices.
More generally, only its pullback along the map to the ambient
vertex space is read. The all-open wire slice always has positive mass. -/
theorem elbowFreeProbability_le_partition {X : Type}
    (hK : 0 ≤ K) (hg : 0 < g) (R : Setoid X) (i : ElbowVertex a b M → X) :
    elbowFreeProbability a b M K g ≤
      orderedFKWireSliceAverage
        (Sum.elim (elbowSrc a b M) (orderedExteriorWireSrc R i))
        (Sum.elim (elbowDst a b M) (orderedExteriorWireDst R i))
        (Sum.elim (elbowCoupling a b M K g) (fun _ => 1))
        (fun U => if elbowCircuit a b M U then 1 else 0) :=
  elbowFreeProbability_le_wired a b M hK hg _ _ _ fun _ => zero_lt_one

open Filter in
/-- Keep the original aspect, lower bound and order of refinement.
Every admissible size and mesh works simultaneously for all wirings. -/
theorem AnnularOddBound.free_and_wired (h : AnnularOddBound K g) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ T : ℕ, 2 ≤ T ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
        ρ ≤ elbowOddProbability (T*b) b M K g ∧
        ρ ≤ elbowFreeProbability (T*b) b M K g ∧
        ∀ (R : Setoid (ElbowVertex (T*b) b M)),
          elbowFreeProbability (T*b) b M K g ≤
            orderedFKWireSliceAverage
              (Sum.elim (elbowSrc (T*b) b M) (orderedExteriorWireSrc R id))
              (Sum.elim (elbowDst (T*b) b M) (orderedExteriorWireDst R id))
              (Sum.elim (elbowCoupling (T*b) b M K g) (fun _ => 1))
              (fun U => if elbowCircuit (T*b) b M U then 1 else 0) := by
  obtain ⟨T,hT,ρ,hρ,hb⟩ := h
  refine ⟨T,hT,ρ,hρ,hb.mono fun b hm => hm.mono fun M hM => ?_⟩
  intro inst
  exact ⟨hM,(by linarith only [hρ] : ρ ≤ 2 * ρ).trans
    (elbowFreeProbability_ge (T*b) b M hK hg hM),
    fun R => elbowFreeProbability_le_partition (T*b) b M hK hg R id⟩

end TFIMCKG
