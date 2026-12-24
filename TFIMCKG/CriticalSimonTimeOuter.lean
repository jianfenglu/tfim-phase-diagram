module
public import TFIMCKG.FieldCutTranslatedVolume
public import TFIMCKG.CriticalSimonSplit
public import TFIMCKG.CriticalSimonLiebShell
/-! The actual finite-volume exit inequality before any outer-volume limit.
The proved finite Simon–Lieb inequality is applied with its endpoint
at the genuine outer permanent plus ghost. No DSS premise is required. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem criticalQuantumShell_time_outer_simon {I U G H : Type*}
    [Fintype I] [Fintype U] [Fintype G] [Fintype H]
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (o : Site L) (x : I → Site L)
    (p q : G → U) (y : I → U) (h : H → U) (A : G → ℝ) (B : H → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) :
    let src := fkSplitBoundarySrc (spinSpatialSrc (b:=b)) p x
    let dst := fkSplitBoundaryDst (spinSpatialDst (b:=b)) q y
    let J := Sum.elim (Sum.elim (fun _ : SpinSpatialBond L b => K) A) (fun _ : I => K)
    let m := ghostPinnedQuantumMean src dst (Sum.inr ∘ h) J B g
    m (.inl o) ≤
      K * ∑ i : I, criticalTimeMean L b K g o (x i) * m (.inr (y i)) := by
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
  change m (.inl o) ≤ _
  have hlim :=
    (criticalMesh_tanh_strength_tendsto K).mul
      (tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
        (fkCriticalMeshAverage_tendsto_trace L b K g hK hg o (x i)).mul (hm (.inr (y i)))))
  refine le_of_tendsto_of_tendsto' (hm (.inl o)) hlim (fun M => ?_)
  have hi := ghostTrotter_spatialExit_simon M s d (fun _ => K) p q A x y
    (fun _ => K) h B g hg o (fun _ => hK) hA (fun _ => hK) hB
  refine hi.trans_eq ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let w := Real.tanh (K/((M:ℝ)+1))
  let J₀ := fkCriticalMeshCorrelation L M b K g o (x i)
  let m₀ := mM M (.inr (y i))
  calc
    _ = ∑ t : Fin (M+1), (w * J₀ t) * m₀ := by
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun z : ℝ => w*z*m₀) (spinGraphFK_connection_eq_physical L M b K g o (x i) t)
    _ = _ := by
      change (∑ t : Fin (M+1), (w * J₀ t) * m₀) =
        (((M:ℝ)+1) * w) * ((((M:ℝ)+1)⁻¹ * ∑ t, J₀ t) * m₀)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      field_simp

end TFIMCKG
