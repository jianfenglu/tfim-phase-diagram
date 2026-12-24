module

public import TFIMCKG.NewResults.Tile.Elbow

/-!
# Critical four-tile comparisons at each fixed aspect

Appendix J.6, L5184–5211 and J.8.1, L5283–5287. Take the arm
length to be T times the width. T = 1 recovers the four equal-arm
tiles. For every fixed T the same constant works at all widths.
The straight and elbow odd weights are compared before division.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open FourTiles Filter
open scoped Classical

def FourTiles.passageMass {V E I : Type} [Fintype E] [Fintype I]
    (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ) (i : Fin 4) :=
  orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c)) (passage s d p q i)

variable (a b M : ℕ) [NeZero (a+b+a)]

def plusPassageMass (K g : ℝ) (i : Fin 4) :=
  let p := plusBottom a b M
  let q := plusLeft a b M
  let s := graphFKSrc (M := M) (cylinderSrc (w := a+b+a) (h := a+b+a))
  let d := graphFKDst (M := M) (cylinderDst (w := a+b+a) (h := a+b+a))
  passageMass s d p q (plusTileCoupling a b M K g) (plusJoint b M K) i

theorem plus_passage_ge {K g η : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hη : 0 ≤ η)
    (ho : η * plusTotal a b M K g true ≤ plusOdd a b M K g false) (i : Fin 4) :
    min (η/2) (1/8) ≤ plusPassageMass a b M K g i / plusTotal a b M K g false :=
  passage_probability_ge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusTileCoupling_nonneg a b M hK hg)
    (plusJoint_nonneg b M hK) hη (plusTop a b M) 3 (plus_compare a b M hK hg).1 ho i

/-- The raw comparisons of (J.29), together with the resulting
probability bound for each specified tile. -/
theorem critical_plus_comparison_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (T : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℕ, 1 ≤ b → ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
      plusSeparated (T*b) b M K g ≤ plusTotal (T*b) b M K g true ∧
      plusTotal (T*b) b M K g true ≤ plusTotal (T*b) b M K g false ∧
      η * plusTotal (T*b) b M K g true ≤ plusOdd (T*b) b M K g true ∧
      plusOdd (T*b) b M K g true ≤ plusOdd (T*b) b M K g false ∧
      ∀ i, min (η/2) (1/8) ≤ plusPassageMass (T*b) b M K g i / plusTotal (T*b) b M K g false := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨c,hc,h⟩ := critical_freeOddProbability_of_inputs hBG g hg (4*(2*T+1))
  refine ⟨c/2,half_pos hc,fun b hb => ?_⟩
  have he : 4*(T*b+b+T*b) = 4*(2*T+1)*b := by ring
  have hn : 1 ≤ 4*(T*b+b+T*b) := by omega
  have ha : b ≤ 4*(2*T+1) * (4*(T*b+b+T*b)) := by
    have hh : 1 ≤ 4*(2*T+1) := by omega
    exact le_trans (by omega : b ≤ 4*(T*b+b+T*b)) (Nat.le_mul_of_pos_left _ hh)
  filter_upwards [(h _ _ hb hn ha he.le).1] with M hm inst
  obtain ⟨hs,ht,ho⟩ := plus_compare (T*b) b M hK hg
  have hw := (le_div_iff₀ (plusTotal_pos (T*b) b M K g true)).mp
    (hm.trans (freeOddProbability_le_straight (T*b) b M hK hg))
  exact ⟨hs,ht,hw,ho,plus_passage_ge _ _ _ hK hg (half_pos hc).le (hw.trans ho)⟩

end TFIMCKG
