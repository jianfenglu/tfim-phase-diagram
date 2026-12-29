module
public import TFIMCKG.FieldCutTranslatedVolume
public import TFIMCKG.CriticalGhostRotation

/-! # Transferring the one-step bound to the thermal limit

At fixed radius, a strict bound on the infinite positive-field mean
eventually controls every mesh point. A translated volume comparison
handles the spatial sites and periodic rotation handles all times.
We pass the step inequality through the mesh limit before taking the
volume limit, so no uniformity in the radius is needed. -/
public section
namespace TFIMCKG
open Filter
open scoped Topology

private theorem free_mesh_tendsto {L : ℕ} (K g v : ℝ) (hg : 0 < g) (z : Site L) :
    Tendsto (fun M => ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free))
      spinSpatialDst id (fun _ => K) (fun _ => v) g z 0)
      atTop (𝓝 (tfimLongitudinalFiniteMean L .free K g v z)) := by
  rw [← fieldGhost_quantumMean_eq]
  exact ghost_trotterMean_tendsto_pinnedQuantum (spinSpatialSrc (L:=L) (b:=.free))
    spinSpatialDst id (fun _ => K) (fun _ => v) g hg z

private theorem free_mesh_eventually_le (R : ℕ) {K g v B : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v)
    (hB : thermalInfinitePositiveField K g v < B) :
    ∀ᶠ M in atTop, ∀ (z : Site (2*R+1)) (t : Fin (M+1)),
      ghostTrotterMean M (spinSpatialSrc (L:=2*R+1) (b:=.free))
        spinSpatialDst id (fun _ => K) (fun _ => v) g z t ≤ B := by
  refine eventually_all.mpr fun z => ?_
  have hz := (fieldMean_offcenter_sandwich (R := R) (k := R) le_rfl z
    (by have := z.1.isLt; omega) (by have := z.2.isLt; omega) hK hg.le hv).2
  have hR := (thermalCenteredMean_volume_mono hK hg.le hv).ge_of_tendsto
    (thermalPositiveField_tendsto hK hg.le hv) (R+R)
  filter_upwards [(free_mesh_tendsto K g v hg z).eventually_le_const
    ((hz.trans hR).trans_lt hB)] with M hM t
  exact (ghostTrotterConnection_eq_timeZero M (spinSpatialSrc (L:=2*R+1) (b:=.free))
    spinSpatialDst id (fun _ => K) g (fun _ => v) z t).trans_le hM

/-- A finite-mesh step under a uniform pointwise bound descends to the
infinite positive-field magnetization under a strict bound at one point. -/
theorem thermal_step_of_inputs (g : ℝ) (hg : 0 < g) (P A D : ℝ) (hD : 0 < D)
    (step : ∀ (L M : ℕ) (k h B : ℝ), k ≤ P → 0 < h → h ≤ 1 → 0 < B → 0 < k - D * B →
      (∀ (z : Site L) (t : Fin (M+1)), ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free))
        spinSpatialDst id (fun _ => k) (fun _ => h) g z t ≤ B) →
      ∀ z : Site L, ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free)) spinSpatialDst id
        (fun _ => k-D*B) (fun _ => h/2) g z 0 ≤
        ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free)) spinSpatialDst id
          (fun _ => k) (fun _ => h) g z 0 / 2 + A * B^2) :
    ∀ k h B : ℝ, k ≤ P → 0 < h → h ≤ 1 → 0 < B → 0 < k - D * B →
      thermalInfinitePositiveField k g h < B →
      thermalInfinitePositiveField (k - D * B) g (h/2) ≤
        thermalInfinitePositiveField k g h / 2 + A * B^2 := by
  intro k h B hkP hh hh₁ hB hshift hbound
  have hk := (mul_pos hD hB).trans (sub_pos.mp hshift)
  refine le_of_tendsto_of_tendsto'
    (thermalPositiveField_tendsto hshift.le hg.le (half_pos hh).le)
    (((thermalPositiveField_tendsto hk.le hg.le hh.le).div_const 2).add_const _) ?_
  intro R
  refine le_of_tendsto_of_tendsto
    (free_mesh_tendsto (k-D*B) g (h/2) hg (criticalBoxCenter R))
    (((free_mesh_tendsto k g h hg (criticalBoxCenter R)).div_const 2).add_const _) ?_
  filter_upwards [free_mesh_eventually_le R hk.le hg hh.le hbound] with M hM
  exact step _ M k h B hkP hh hh₁ hB hshift hM (criticalBoxCenter R)

end TFIMCKG
