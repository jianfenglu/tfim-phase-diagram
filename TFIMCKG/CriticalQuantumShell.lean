module
public import TFIMCKG.CriticalTrotterSplit

/-! End-to-end critical static shell reduction with explicit cited equilibrium
inputs: finite Ising signed-field comparison and positive ordered hard-boundary
limit. The finite dynamics and Trotter exponents are not part of the premises. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

abbrev SpinSpatialBond (L : ℕ) (b : Boundary) := {e // e ∈ bonds L b}

def spinSpatialSrc {L : ℕ} {b : Boundary} (e : SpinSpatialBond L b) : Site L :=
  (fkSpatialEdgePair e).1

def spinSpatialDst {L : ℕ} {b : Boundary} (e : SpinSpatialBond L b) : Site L :=
  (fkSpatialEdgePair e).2

theorem spinGraphFK_connection_eq_physical (L M : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (t : Fin (M+1)) :
    fkConnectionProb (graphFKSrc (spinSpatialSrc (L:=L) (b:=b)))
      (graphFKDst spinSpatialDst) (graphFKCoupling M (fun _ => K) g) (x,0) (y,t) =
    fkCriticalMeshCorrelation L M b K g x y t := by
  classical
  let s := graphFKSrc (M:=M) (spinSpatialSrc (L:=L) (b:=b))
  let d := graphFKDst (M:=M) (spinSpatialDst (L:=L) (b:=b))
  let J := graphFKCoupling (V:=Site L) (E:=SpinSpatialBond L b) M (fun _ => K) g
  refine fkFreeConnection_iso (Equiv.refl _) (Equiv.refl _) s d J
    fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g) ?_ ?_ (x,0) (y,t)
  · intro e
    cases e <;> rfl
  · intro e
    cases e <;> exact Or.inl ⟨rfl,rfl⟩

section Outer
variable {I : Type*} [Fintype I]

def ghostPinnedQuantumMean {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (z : V) : ℝ :=
  graphPinnedQuantumMean (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    (Sum.elim J B) g ∅ (extraGraphGhostSet V) true (fun a => spin (a (.inl z)))

theorem ghostTrotterMean_nonneg {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (M : ℕ) (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ k, 0 ≤ B k)
    (z : V) (t : Fin (M+1)) :
    0 ≤ ghostTrotterMean M s d h J B g z t := by
  have hw (e : GhostTrotterEdge V E H M) : 0 ≤ ghostTrotterStrength M J g B e := by
    cases e with
    | inl e => exact graphFKCoupling_nonneg M J g hg hJ e
    | inr e => exact div_nonneg (hB e.1) (by positivity)
  unfold ghostTrotterMean fkConnectionProb fkFreeAverage
  exact div_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (fkFreeBondMarginal_nonneg _ _ _ hw a) (by dsimp; split <;> norm_num))
    (fkFreePartition_pos _ _ _ hw).le

/-- With the literature inputs kept explicit, derive the exact ordered-side
shell sum for the actual square Born law. In particular, the finite mesh exit
and its time normalization are no longer premises. -/
theorem criticalQuantumShell_of_outerLimits (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (o : Site L) (x : I → Site L)
    (U : ℕ → Type*) (G H : ℕ → Type*) [∀ N, Fintype (U N)]
    [∀ N, Fintype (G N)] [∀ N, Fintype (H N)]
    (p q : ∀ N, G N → U N) (y : ∀ N, I → U N)
    (h : ∀ N, H N → U N) (A : ∀ N, G N → ℝ) (B : ∀ N, H N → ℝ)
    (hA : ∀ N e, 0 ≤ A N e) (hB : ∀ N e, 0 ≤ B N e)
    (hDSS : ∀ (M : ℕ) (v : GraphFKVertex (Site L) M) (t : ℝ)
        (F : GraphFKVertex (Site L) M → ℝ), 0 ≤ t →
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F + fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F - fkSingleSiteField v t) (o,0) ≤
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v (-t)) (o,0))
    (mstar : ℝ) (hmstar : 0 < mstar)
    (hlim : ∀ q₀ : Option I, Tendsto (fun N =>
      ghostPinnedQuantumMean (fkSplitBoundarySrc (spinSpatialSrc (b:=b)) (p N) x)
        (fkSplitBoundaryDst spinSpatialDst (q N) (y N)) (Sum.inr ∘ h N)
        (Sum.elim (Sum.elim (fun _ => K) (A N)) (fun _ => K)) (B N) g
        (q₀.elim (.inl o) (fun j => .inr (y N j))))
      atTop (𝓝 mstar)) :
    1 ≤ K * Real.exp (2*g) * ∑ i, criticalBornCorrelation L b K g o (x i) := by
  let s := spinSpatialSrc (L:=L) (b:=b)
  let d := spinSpatialDst (L:=L) (b:=b)
  let src (N : ℕ) := fkSplitBoundarySrc s (p N) x
  let dst (N : ℕ) := fkSplitBoundaryDst d (q N) (y N)
  let J (N : ℕ) := Sum.elim (Sum.elim (fun _ : SpinSpatialBond L b => K) (A N)) (fun _ : I => K)
  let z (N : ℕ) (q₀ : Option I) : Site L ⊕ U N := q₀.elim (.inl o) (fun j => .inr (y N j))
  let mM (N M : ℕ) (i : Option I) : ℝ :=
    ghostTrotterMean M (src N) (dst N) (Sum.inr ∘ h N) (J N) (B N) g (z N i) 0
  let m (N : ℕ) (i : Option I) : ℝ :=
    ghostPinnedQuantumMean (src N) (dst N) (Sum.inr ∘ h N) (J N) (B N) g (z N i)
  have hm (N : ℕ) (i : Option I) : Tendsto (fun M => mM N M i) atTop (𝓝 (m N i)) :=
    ghost_trotterMean_tendsto_pinnedQuantum _ _ _ _ _ g hg _
  have hJ (N : ℕ) (e : (SpinSpatialBond L b ⊕ G N) ⊕ I) : 0 ≤ J N e := by
    rcases e with ((e|e)|e)
    · exact hK
    · exact hA N e
    · exact hK
  have hpos (N M : ℕ) (i : I) : 0 ≤ mM N M (some i) :=
    ghostTrotterMean_nonneg _ _ _ _ _ _ _ hg (hJ N) (hB N) _ _
  refine criticalPeriodicExit_of_ordered_limits L b K g hK hg o x mstar hmstar mM m hpos hm hlim ?_
  refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun M => ?_
  have hi := ghostTrotter_spatialExit M s d (fun _ => K) (p N) (q N) (A N) x (y N)
    (fun _ => K) (h N) (B N) g hg o (fun _ => hK) (hA N) (fun _ => hK) (hB N) (hDSS M)
  refine hi.trans_eq ?_
  apply Finset.sum_congr rfl
  intro u _
  have he := spinGraphFK_connection_eq_physical L M b K g o (x u.1) u.2
  have hterm := congrArg (fun r : ℝ =>
    Real.tanh (K/((M:ℝ)+1)) * r * mM N M (some u.1)) he
  exact hterm

end Outer
end TFIMCKG
