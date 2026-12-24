module
public import TFIMCKG.DisorderedSimonTorusContraction
public import TFIMCKG.DisorderedSimonSusceptibilityShell
public import TFIMCKG.DisorderedBGCenteredSpatialLimit

/-! A single contractive inner square yields exponential spatial
clustering. The mesh limit is taken at each fixed torus, after the
uniform contraction; an arbitrary free square then embeds in a torus
large enough that its spatial pairs do not see wraparound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology Classical BigOperators

theorem disorderedSimonTorus_born_decay {r L : ℕ} (h : 2*r+3≤L)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (hc : criticalTimeExitCoeff r K g<1/2)
    (x y : Site L) :
    criticalBornCorrelation L .periodic K g x y≤
      2*Real.exp (-(disorderedLatticeDistance .periodic x y:ℝ)/(((2*r+1:ℕ):ℝ)/Real.log 2)) := by
  let _ : NeZero L := ⟨by omega⟩
  have hm := (tendsto_order.mp (criticalMeshExitCoeff_tendsto r K g hK hg)).2 _ hc
  apply le_of_tendsto (fkTrotterSameTimeConnection_tendsto L .periodic K g hg x y)
  filter_upwards [hm] with n hn
  exact (disorderedSimonTorus_mesh_geometric h n K g hK hg hn.le (x,0) (y,0)).trans
    (disordered_half_pow_blocks_exp (2*r+1) (disorderedLatticeDistance .periodic x y) (by omega))

theorem disordered_free_embed_torus_distance {S L : ℕ} (h : S≤L) (hL : 2*S≤L)
    (x y : Site S) :
    disorderedLatticeDistance .periodic (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y)=
      disorderedLatticeDistance .free x y := by
  have hx₁ := x.1.isLt
  have hx₂ := x.2.isLt
  have hy₁ := y.1.isLt
  have hy₂ := y.2.isLt
  have h₁ : Nat.dist x.1.val y.1.val≤L-Nat.dist x.1.val y.1.val := by unfold Nat.dist; omega
  have h₂ : Nat.dist x.2.val y.2.val≤L-Nat.dist x.2.val y.2.val := by unfold Nat.dist; omega
  change min (Nat.dist x.1.val y.1.val) (L-Nat.dist x.1.val y.1.val)+
      min (Nat.dist x.2.val y.2.val) (L-Nat.dist x.2.val y.2.val)=
      Nat.dist x.1.val y.1.val+Nat.dist x.2.val y.2.val
  rw [min_eq_left h₁,min_eq_left h₂]

theorem disordered_BornDecay_of_strict_simon_shell (r : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (hc : criticalTimeExitCoeff r K g<1/2) :
    DisorderedFreeSquareEqualTimeDecay K g 2 (((2*r+1:ℕ):ℝ)/Real.log 2) := by
  intro S x y
  let L := 2*S+2*r+3
  have hL : 2*r+3≤L := by dsimp [L]; omega
  have hfit : S≤L := by dsimp [L]; omega
  let e := upperSquareSiteEmbedding hfit
  have h := criticalBornCorrelation_le_upperSquare hfit .periodic K g hK hg x y
  have hD := disorderedSimonTorus_born_decay hL K g hK hg hc (e x) (e y)
  have he := disordered_free_embed_torus_distance hfit (by dsimp [L]; omega) x y
  change disorderedLatticeDistance .periodic (e x) (e y)=_ at he
  rw [he] at hD
  exact h.trans hD

theorem disorderedFreeSquareEqualTimeDecay_of_infiniteSusceptibility (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (hχ : DisorderedInfiniteSusceptibilityFinite K g) :
    ∃ ξ : ℝ,0<ξ ∧ DisorderedFreeSquareEqualTimeDecay K g 2 ξ := by
  obtain ⟨r,hr⟩ := disordered_exists_strict_simon_shell_of_susceptibility K g hK hg hχ
  refine ⟨((2*r+1:ℕ):ℝ)/Real.log 2,div_pos (by positivity) (Real.log_pos (by norm_num)),?_⟩
  exact disordered_BornDecay_of_strict_simon_shell r K g hK hg hr

theorem disorderedFreeSquareBG_of_infiniteSusceptibility (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (hχ : DisorderedInfiniteSusceptibilityFinite K g) :
    ∃ ξ : ℝ,0<ξ ∧ DisorderedFreeSquareBG K g (Real.exp (2*g)*2) ξ := by
  obtain ⟨ξ,hξ,hdecay⟩ := disorderedFreeSquareEqualTimeDecay_of_infiniteSusceptibility K g hK hg hχ
  exact ⟨ξ,hξ,disorderedFreeSquareBG_of_equalTime K g 2 ξ hK hg hdecay⟩

theorem disorderedCenteredSpatialDecay_of_infiniteSusceptibility (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (hχ : DisorderedInfiniteSusceptibilityFinite K g) :
    ∃ ξ : ℝ,0<ξ ∧ DisorderedCenteredSpatialDecay K g 2 ξ := by
  obtain ⟨ξ,hξ,hSpace⟩ := disorderedFreeSquareEqualTimeDecay_of_infiniteSusceptibility K g hK hg hχ
  refine ⟨ξ,hξ,?_⟩
  intro a b
  apply le_of_tendsto (disorderedCenteredBornPair_tendsto K g hK hg a b)
  apply Eventually.of_forall
  intro n
  let R := disorderedCenteredPairRadius a b n
  let y := disorderedCenteredPairTarget a b n
  have ha : a.2≤R := (le_max_left ..).trans (Nat.le_add_right ..)
  have hb : b.2≤R := (le_max_right ..).trans (Nat.le_add_right ..)
  have hd (c : DisorderedSignedOffset) (hc : c.2≤R) :
      Nat.dist R (disorderedCenteredIndex R c hc).val=c.2 := by
    cases hC : c.1 <;> simp [disorderedCenteredIndex,hC,Nat.dist]
    omega
  have hD : disorderedLatticeDistance .free (criticalBoxCenter R) y=a.2+b.2 := by
    change Nat.dist R (disorderedCenteredIndex R a ha).val+
      Nat.dist R (disorderedCenteredIndex R b hb).val=_
    rw [hd a ha,hd b hb]
  have h := hSpace (2*R+1) (criticalBoxCenter R) y
  rw [hD] at h
  exact h

/-- Standard sharpness input means only finite integrated susceptibility
in the strict disordered phase; it makes no exponential-decay assertion. -/
def DisorderedPositiveFieldSusceptibilitySharpness : Prop :=
  ∀ K g : ℝ,0≤K → 0<g → K<tfimThermalCriticalCoupling g →
    DisorderedInfiniteSusceptibilityFinite K g

end TFIMCKG
