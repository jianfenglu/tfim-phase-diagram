module
public import TFIMCKG.FieldCutShortSlabGhostResponse
public import TFIMCKG.FieldCutShortSlabParameters
/-! The sole remaining spatial input for the high-coupling ordered point:
a uniform probability of at least R good rods in the center component.
Once that input is paid, the exact mesh, normalization, thermodynamic limit,
and positive-field limit follow internally. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def fieldSlabSpatialClusterMass (R M N : ℕ) (K g v : ℝ) : ℝ :=
  let V := Site (2*R+1)
  let s := spinSpatialSrc (L:=2*R+1) (b:=.free)
  let d := spinSpatialDst (L:=2*R+1) (b:=.free)
  let J : SpinSpatialBond (2*R+1) .free → ℝ := fun _ => K
  let B : V → ℝ := fun _ => v
  let src := ghostTrotterSrc (n:=M) s (id : V → V)
  let dst := ghostTrotterDst (H:=V) (n:=M) d
  let W : GhostTrotterEdge V (SpinSpatialBond (2*R+1) .free) V M → ℝ := ghostTrotterStrength M J g B
  orderedFKEventMass src dst W
    (fun w => R ≤ (fieldSlabConnectedRods (fieldSlabCut M N) s d (criticalBoxCenter R) w).card) /
    fkFreePartition src dst W

theorem fieldSlabMeshMean_ge_cluster (R M N : ℕ) (K g v : ℝ)
    (hN : 2 ≤ N) (hM : 2*N ≤ M+1) (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) :
    (1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ)))))) * fieldSlabSpatialClusterMass R M N K g v ≤
      ghostTrotterMean M (spinSpatialSrc (L:=2*R+1) (b:=.free)) spinSpatialDst id
        (fun _=>K) (fun _=>v) g (criticalBoxCenter R) 0 := by
  let V := Site (2*R+1)
  let m := fieldSlabCut M N
  let s := spinSpatialSrc (L:=2*R+1) (b:=.free)
  let d := spinSpatialDst (L:=2*R+1) (b:=.free)
  let J : SpinSpatialBond (2*R+1) .free → ℝ := fun _ => K
  let B : V → ℝ := fun _ => v
  let src := ghostTrotterSrc (n:=M) s (id : V → V)
  let dst := ghostTrotterDst (H:=V) (n:=M) d
  let W : GhostTrotterEdge V (SpinSpatialBond (2*R+1) .free) V M → ℝ := ghostTrotterStrength M J g B
  let o := criticalBoxCenter R
  let P := fun w => R ≤ (fieldSlabConnectedRods (M:=M) m s d o w).card
  let C := fun w => fkIntrinsicConnected src dst w (.inr ()) (.inl (o,0))
  let mass := orderedFKEventMass src dst W
  let A := mass P
  let Z := fkFreePartition src dst W
  have hW : ∀ e, 0 ≤ W e := fieldSlabGhostCoupling_nonneg M J B g hg (fun _=>hK) (fun _=>hv)
  have hZ : 0 < Z := fkFreePartition_pos src dst W hW
  have hA : 0 ≤ A := orderedFKEventMass_nonneg src dst W hW P
  have hR := (fieldSlabCut_ratio_bounds hN hM).1
  have hb := fieldSlabGhost_many_response (M:=M) (m:=m) (n:=R)
    ((fieldSlabCut_le hN).trans (by omega)) s d J g v hg hv (fun _=>hK) o
  have hc : 1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ))))) ≤
      1-Real.exp (-(v*((m:ℝ)/((M:ℝ)+1))*(R:ℝ))) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [show v*((R:ℝ)/(2*(N:ℝ))) = (v*(1/(2*(N:ℝ))))*(R:ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hv) (by positivity)
  have hraw : (1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ)))))) * A ≤ mass C :=
    (mul_le_mul_of_nonneg_right hc hA).trans hb
  have hnorm :
      ghostTrotterMean M s d id J B g o 0 = mass C / Z := by
    unfold ghostTrotterMean fkConnectionProb fkFreeAverage mass orderedFKEventMass
    apply congrArg₂ (·/·) _ rfl
    apply Finset.sum_congr rfl
    intro w _
    change _ * (if C w then 1 else 0) = _
    by_cases h : C w <;> simp [h,C] <;> first | rfl | ring
  change _ * (A/Z) ≤ ghostTrotterMean M s d id J B g o 0
  rw [hnorm,← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hZ).mpr hraw

/-- Nonempty actual ordered set from the center-cluster mass bound.
The required cluster probability is uniform in v>0 and sufficiently fine
meshes, not a claimed independent or continuum surrogate. -/
theorem tfim_thermalOrdered_of_shortSlab_mass {K g c : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hg : 0 < g) (hc : 0 < c)
    (hP : ∀ (R : ℕ) (v : ℝ), 0 < v → ∀ᶠ M : ℕ in atTop,
      c ≤ fieldSlabSpatialClusterMass R M N K g v) :
    K ∈ thermalOrderedSet g := by
  apply (thermalOrderedSet_iff hK hg.le).mpr
  refine hc.trans_le ?_
  have hL (R : ℕ) (v : ℝ) (hv : 0 < v) :
      c*(1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ)))))) ≤ thermalCenteredMean R K g v := by
    let s := spinSpatialSrc (L:=2*R+1) (b:=.free)
    let d := spinSpatialDst (L:=2*R+1) (b:=.free)
    have ht := ghost_trotterMean_tendsto_pinnedQuantum s d id (fun _=>K) (fun _=>v) g hg (criticalBoxCenter R)
    change Tendsto (fun M : ℕ => ghostTrotterMean M s d (id : Site (2*R+1) → Site (2*R+1))
      (fun _=>K) (fun _=>v) g (criticalBoxCenter R) 0) atTop
      (𝓝 (ghostPinnedQuantumMean (spinSpatialSrc (L:=2*R+1) (b:=.free)) spinSpatialDst id
        (fun _=>K) (fun _=>v) g (criticalBoxCenter R))) at ht
    rw [fieldGhost_quantumMean_eq] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [hP R v hv,eventually_ge_atTop (2*N)] with M hM hM'
    have hp : 0 ≤ 1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ))))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have h := fieldSlabMeshMean_ge_cluster R M N K g v hN (by omega) hK hg hv.le
    have h' := mul_le_mul_of_nonneg_right hM hp
    exact h'.trans (by simpa only [mul_comm] using h)
  obtain ⟨Q,hQ,hQ₀⟩ := tfimThermalMagnetization_limit hK hg.le
  apply ge_of_tendsto hQ₀
  have hvpos : ∀ᶠ v : ℝ in 𝓝[>] 0, v∈Set.Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hvpos] with v hv
  have hv : 0 < v := hv
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hdiv : 0 < v/(2*(N:ℝ)) := div_pos hv (by positivity)
  have hInf : Tendsto (fun R:ℕ => (v/(2*(N:ℝ)))*(R:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩ := exists_nat_ge (b/(v/(2*(N:ℝ))))
    filter_upwards [eventually_ge_atTop n] with j hj
    exact ((div_le_iff₀ hdiv).mp hn).trans (by
      have hj' : (n:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hj' hdiv.le)
  have hExp : Tendsto (fun R:ℕ => Real.exp (-(v*((R:ℝ)/(2*(N:ℝ)))))) atTop (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hInf) using 1
    funext R
    simp only [Function.comp_apply]
    congr 2
    ring
  have hcoef : Tendsto (fun R:ℕ => c*(1-Real.exp (-(v*((R:ℝ)/(2*(N:ℝ))))))) atTop (𝓝 c) := by
    simpa only [sub_zero,mul_one] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hExp).const_mul c
  exact le_of_tendsto_of_tendsto' hcoef (hQ v hv) (fun R=>hL R v hv)

end TFIMCKG
