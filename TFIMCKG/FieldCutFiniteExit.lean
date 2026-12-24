module
public import TFIMCKG.FieldCutTranslatedVolume
/-! The actual finite-volume exit inequality before any outer-volume limit.
It uses only the ordinary finite signed-field comparison on the free inner
box. The exterior field may be arbitrarily weak. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem criticalQuantumShell_finite_outer {I U G H : Type*}
    [Fintype I] [Fintype U] [Fintype G] [Fintype H]
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (o : Site L) (x : I → Site L)
    (p q : G → U) (y : I → U) (h : H → U) (A : G → ℝ) (B : H → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e)
    (hDSS : ∀ (M : ℕ) (v : GraphFKVertex (Site L) M) (t : ℝ)
        (F : GraphFKVertex (Site L) M → ℝ), 0 ≤ t →
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F + fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F - fkSingleSiteField v t) (o,0) ≤
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=b))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v (-t)) (o,0)) :
    let src := fkSplitBoundarySrc (spinSpatialSrc (b:=b)) p x
    let dst := fkSplitBoundaryDst (spinSpatialDst (b:=b)) q y
    let J := Sum.elim (Sum.elim (fun _ : SpinSpatialBond L b => K) A) (fun _ : I => K)
    let m := ghostPinnedQuantumMean src dst (Sum.inr ∘ h) J B g
    m (.inl o) ≤
      K * Real.exp (2*g) *
      ∑ i : I, criticalBornCorrelation L b K g o (x i) * m (.inr (y i)) := by
  let s := spinSpatialSrc (L:=L) (b:=b)
  let d := spinSpatialDst (L:=L) (b:=b)
  let src := fkSplitBoundarySrc s p x
  let dst := fkSplitBoundaryDst d q y
  let J := Sum.elim (Sum.elim (fun _ : SpinSpatialBond L b => K) A) (fun _ : I => K)
  let mM (M : ℕ) (z : Site L ⊕ U) := ghostTrotterMean M src dst (Sum.inr ∘ h) J B g z 0
  let m (z : Site L ⊕ U) := ghostPinnedQuantumMean src dst (Sum.inr ∘ h) J B g z
  have hm (z : Site L ⊕ U) : Tendsto (fun M => mM M z) atTop (𝓝 (m z)) :=
    ghost_trotterMean_tendsto_pinnedQuantum _ _ _ _ _ g hg _
  have hJ (e : (SpinSpatialBond L b ⊕ G) ⊕ I) : 0 ≤ J e := by
    rcases e with ((e|e)|e)
    · exact hK
    · exact hA e
    · exact hK
  have hpos (M : ℕ) (i : I) : 0 ≤ mM M (.inr (y i)) :=
    ghostTrotterMean_nonneg _ _ _ _ _ _ _ hg hJ hB _ _
  change m (.inl o) ≤ _
  have hlim :=
    ((criticalMesh_tanh_strength_tendsto K).mul_const (Real.exp (2*g))).mul
      (tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
        (fkTrotterSameTimeConnection_tendsto L b K g hg o (x i)).mul (hm (.inr (y i)))))
  refine le_of_tendsto_of_tendsto' (hm (.inl o)) hlim (fun M => ?_)
  refine criticalPeriodic_exit_sum L M b K g hK hg o x
    (fun i => mM M (.inr (y i))) (hpos M) _ ?_
  have hi := ghostTrotter_spatialExit M s d (fun _ => K) p q A x y
    (fun _ => K) h B g hg o (fun _ => hK) hA (fun _ => hK) hB (hDSS M)
  refine hi.trans_eq ?_
  apply Finset.sum_congr rfl
  intro u _
  have he := spinGraphFK_connection_eq_physical L M b K g o (x u.1) u.2
  exact congrArg (fun r : ℝ => Real.tanh (K/((M:ℝ)+1)) * r * mM M (.inr (y u.1))) he

end TFIMCKG
