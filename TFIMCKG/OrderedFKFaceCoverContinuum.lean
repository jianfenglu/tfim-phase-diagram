module
public import TFIMCKG.OrderedFKRectFaceNormalized
public import TFIMCKG.OrderedFKExposedFaceCoverActual

/-! A whole-row continuum crossing yields one short interval with
small no-contact probability, without interchanging a selected
interval and the mesh limit. Finite simultaneous convergence and
strict slack handle that quantifier exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {V E X : Type*} [Fintype V] [Fintype E] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

theorem orderedFKFaceCover_some_lowFailure_continuum
    (s d : E → V) (J : E → ℝ) (g : ℝ) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (mask : E → Bool) (T : Finset V) (D : Finset X) (hD : D.Nonempty)
    (I : X → Finset V) (p : ℝ) (hp : 0 ≤ p)
    (hCross : orderedPlainContinuumNoCross s d J g mask (· ∈ D.biUnion I) (· ∈ T) hJ hg.le ≤ p^D.card) :
    ∃ i ∈ D, orderedPlainContinuumNoCross s d J g mask (· ∈ I i) (· ∈ T) hJ hg.le ≤ p := by
  classical
  let full := orderedPlainContinuumNoCross s d J g mask (· ∈ D.biUnion I) (· ∈ T) hJ hg.le
  let f (i : X) := orderedPlainContinuumNoCross s d J g mask (· ∈ I i) (· ∈ T) hJ hg.le
  let fullM (M : ℕ) := orderedPlainMeshNoCross M s d J g mask (· ∈ D.biUnion I) (· ∈ T)
  let fM (i : X) (M : ℕ) := orderedPlainMeshNoCross M s d J g mask (· ∈ I i) (· ∈ T)
  change full ≤ p^D.card at hCross
  change ∃ i ∈ D, f i ≤ p
  by_contra hNo
  push Not at hNo
  obtain ⟨i₀,hi₀,hMin⟩ := D.exists_min_image f hD
  let q := (p+f i₀)/2
  have hq : p < q := by dsimp [q]; linarith only [hNo _ hi₀]
  have hq₀ : 0 < q := hp.trans_lt hq
  have hq' : q < f i₀ := by dsimp [q]; linarith only [hNo _ hi₀]
  have hPow : p^D.card < q^D.card := pow_lt_pow_left₀ hq hp (Finset.card_ne_zero.mpr hD)
  have hFullLim : Tendsto fullM atTop (𝓝 full) :=
    orderedPlainMeshNoCross_tendsto s d J g mask (· ∈ D.biUnion I) (· ∈ T) hJ hg
  have hFMLim (i : X) : Tendsto (fM i) atTop (𝓝 (f i)) :=
    orderedPlainMeshNoCross_tendsto s d J g mask (· ∈ I i) (· ∈ T) hJ hg
  have hUF : ∀ᶠ M in atTop, fullM M < q^D.card :=
    (tendsto_order.mp hFullLim).2 _ (hCross.trans_lt hPow)
  have hAll : ∀ᶠ M in atTop, ∀ i : D, q < fM i.1 M :=
    Filter.eventually_all.mpr (fun i => (tendsto_order.mp (hFMLim i.1)).1 _
      (hq'.trans_le (hMin i.1 i.2)))
  obtain ⟨M,hFM,hLM⟩ := (hUF.and hAll).exists
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) H
  let Z := fkFreePartition (graphFKSrc s) (graphFKDst d) H
  have hZ : 0 < Z := fkFreePartition_pos _ _ _ (graphFKCoupling_nonneg M J g hg hJ)
  have hNorm (U : Finset V) :
      mass (fun w => orderedMeshFaceContacts s d mask U T w = ∅)/Z =
        orderedPlainMeshNoCross M s d J g mask (· ∈ U) (· ∈ T) := by
    have hE : (fun w => orderedMeshFaceContacts (M := M) s d mask U T w = ∅) =
        (fun w => ¬meshMaskedColumnCross s d mask (· ∈ U) (· ∈ T) w) :=
      funext (fun w => propext (orderedFKFaceContact_empty_iff s d mask U T w))
    rw [hE]
    unfold mass Z orderedPlainMeshNoCross
    rw [orderedFKEventMass_div_eq_average]
    congr 1
    funext w
    by_cases hw : meshMaskedColumnCross s d mask (· ∈ U) (· ∈ T) w <;> simp [hw]
  have hMesh : mass (fun w => orderedMeshFaceContacts s d mask (D.biUnion I) T w = ∅) ≤ q^D.card*Z :=
    (div_le_iff₀ hZ).mp ((hNorm _).trans_le hFM.le)
  obtain ⟨i,hi,hBest⟩ := orderedFKMeshFaceCover_some_lowFailure s d J g hJ hg mask T D hD I q hq₀ hMesh
  have hBi : fM i M ≤ q := (hNorm _).symm.trans_le ((div_le_iff₀ hZ).mpr hBest)
  exact (not_le_of_gt (hLM ⟨i,hi⟩)) hBi

end TFIMCKG
