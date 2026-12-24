module

public import TFIMCKG.NewResults.Annulus.HostRing

/-!
# Uniform physical circuit bound at the specified radii

Appendix J.8, pp. 134–135, L5279–5283. The parity lower bound is
used on the original finite mesh. The conditioning event can depend
on every bond outside the annulus. Its mass is assumed positive only
when forming a conditional probability.
-/

public section
namespace TFIMCKG
open Filter
open scoped Classical

variable {K g : ℝ}

/-- Normalized conditional probability in the full torus law. The
walk mask checks the two physical endpoints of every occupied label. -/
theorem elbowFreeProbability_le_torus_conditional
    (a b M : ℕ) [NeZero (a+b+a)] {w n : ℕ} [NeZero w] [NeZero n]
    (z : CylinderVertex w n) (hK : 0 ≤ K) (hg : 0 < g)
    (ha : 1 ≤ a) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)
    (A : (CylinderMeshEdge w n M → Bool) → Prop)
    (hA : ∀ e ∈ ringEdges M z a (a+b+a), orderedFKDoesNotRead A e) :
    let μ := orderedFKEventMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (E := CylinderMeshEdge w n M)
    0 < μ A → elbowFreeProbability a b M K g ≤
      μ (fun U => A U ∧ ∃ x : GraphFKVertex (CylinderVertex w n) M,
        x.1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
        SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (spatialSeam (radialCut z))
          (fun e => U e && decide (e ∈ ringEdges M z a (a+b+a))) x x true) / μ A := by
  intro μ hμ
  apply (le_div_iff₀ hμ).mpr
  refine (elbowFreeProbability_uniform_trial a b M z hK hg ha hw hn A
    (fun e he => hA e (Finset.mem_filter.mp he).2)).trans_eq ?_
  exact orderedFKEventMass_congr _ _ _ _ _
    (fun U => and_congr_right fun _ => shellOdd_iff_annular_walk M z a (a+b+a) U)

/-- One fixed aspect and one positive constant work for the parity
graph, the ordinary free FK law and every exterior event on any
fitting torus chart. The mesh threshold may depend on the width. -/
theorem AnnularOddBound.torus (h : AnnularOddBound K g) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ T : ℕ, 2 ≤ T ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
        ρ ≤ elbowOddProbability (T*b) b M K g ∧
        ρ ≤ elbowFreeProbability (T*b) b M K g ∧
        ∀ (w n : ℕ) [NeZero w] [NeZero n] (z : CylinderVertex w n),
          4*((2*T+1)*b)+4 ≤ w → 4*((2*T+1)*b)+4 ≤ n →
          orderedFKUniformTrial (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (graphFKCoupling M (cylinderCoupling K K K) g)
            (Finset.univ.filter (· ∈ ringEdges M z (T*b) ((2*T+1)*b)))
            (shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
              (Prod.fst ⁻¹' (centeredBox z ((2*T+1)*b) \ centeredBox z (T*b)))
              (spatialSeam (radialCut z)))
            (elbowFreeProbability (T*b) b M K g) := by
  obtain ⟨T,hT,ρ,hρ,hb⟩ := h.free_and_wired hK hg
  refine ⟨T,hT,ρ,hρ,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with b hm hb'
  filter_upwards [hm] with M hM inst
  refine ⟨hM.1,hM.2.1,?_⟩
  intro w n _ _ z hw hn
  rw [show (2*T+1)*b = T*b+b+T*b by ring] at hw hn ⊢
  exact elbowFreeProbability_uniform_trial (T*b) b M z hK hg
    (Nat.mul_pos (by omega) hb') hw hn

end TFIMCKG
