module
public import TFIMCKG.FieldCutLimitExit
public import TFIMCKG.FieldCutFieldLabels
/-! A weak positive field is applied only outside the fixed free inner box.
A mesh-uniform finite-support comparison to a uniform field avoids importing
a hard-plus-boundary limit or identifying it with the order parameter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

abbrev thermalExitSrc {r R : ℕ} (h : r < R) :=
  fkSplitBoundarySrc (spinSpatialSrc (L := 2*r+1) (b := .free))
    (criticalExteriorSrc (h := h)) (criticalExitInner r)

abbrev thermalExitDst {r R : ℕ} (h : r < R) :=
  fkSplitBoundaryDst (spinSpatialDst (L := 2*r+1) (b := .free))
    (criticalExteriorDst (h := h)) (criticalExitExterior h)

abbrev thermalExitJ {r R : ℕ} (h : r < R) (K : ℝ) :
    (SpinSpatialBond (2*r+1) .free ⊕ criticalExteriorBond h) ⊕ CriticalSquareExit r → ℝ :=
  Sum.elim (Sum.elim (fun _ => K) (fun _ => K)) (fun _ => K)

abbrev thermalExitMark {r R : ℕ} (h : r < R) (i : Option (CriticalSquareExit r)) :
    Site (2*r+1) ⊕ criticalSquareBoxComplement h :=
  i.elim (.inl (criticalBoxCenter r)) (fun j => .inr (criticalExitExterior h j))

def thermalExteriorCutMean {r R : ℕ} (h : r < R) (K g v : ℝ) (i : Option (CriticalSquareExit r)) : ℝ :=
  ghostPinnedQuantumMean (thermalExitSrc h) (thermalExitDst h) Sum.inr (thermalExitJ h K)
    (fun _ => v) g (thermalExitMark h i)

set_option maxHeartbeats 900000 in
theorem thermalExit_uniform_split {r R : ℕ} (h : r < R) (K g v : ℝ) (hg : 0 < g)
    (z : Site (2*r+1) ⊕ criticalSquareBoxComplement h) :
    ghostPinnedQuantumMean (thermalExitSrc h) (thermalExitDst h) id (thermalExitJ h K) (fun _ => v) g z =
      tfimLongitudinalFiniteMean (2*R+1) .free K g v (criticalSplitSiteEquiv h z) := by
  rw [← fieldGhost_quantumMean_eq]
  let e := criticalSplitSiteEquiv h
  calc
    _ = ghostPinnedQuantumMean (spinSpatialSrc (L := 2*R+1) (b := .free)) spinSpatialDst
        (e ∘ id) (fun _ => K) (fun _ => v) g (e z) :=
      ghostPinnedQuantumMean_iso e (criticalSplitBondEquiv h) _ _ _ _ id _ _ _ g hg
        (by rintro ((e'|e')|e') <;> rfl) (criticalSplitBond_incidence h) z
    _ = _ := by
      have he := ghostPinnedQuantumMean_relabelFields e
        (spinSpatialSrc (L := 2*R+1) (b := .free)) (spinSpatialDst (L := 2*R+1) (b := .free))
        id (fun _ => K) (fun _ : Site (2*R+1) => v) g hg (e z)
      simpa only [Function.comp_def, id_eq] using he

theorem thermalExteriorCutMean_compare {r R : ℕ} (h : r < R) (K g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v)
    (i : Option (CriticalSquareExit r)) :
    |thermalExteriorCutMean h K g v i -
      tfimLongitudinalFiniteMean (2*R+1) .free K g v (criticalOuterMarked h i)| ≤
      Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1 := by
  let z := thermalExitMark h i
  have hz : criticalSplitSiteEquiv h z = criticalOuterMarked h i := by cases i <;> rfl
  rw [← hz, ← thermalExit_uniform_split h K g v hg]
  have he := ghostPinnedQuantumMean_zeroLeft (thermalExitSrc h) (thermalExitDst h) Sum.inr Sum.inl
    (thermalExitJ h K) (fun _ => v) g hg z
  change |ghostPinnedQuantumMean (thermalExitSrc h) (thermalExitDst h) Sum.inr (thermalExitJ h K)
    (fun _ => v) g z - _| ≤ _
  rw [← he]
  let S : Site (2*r+1) ⊕ criticalSquareBoxComplement h → ℝ :=
    Sum.elim (fun _ => 0) (fun _ => v)
  have ht : Sum.elim (Sum.inl : Site (2*r+1) → Site (2*r+1) ⊕ criticalSquareBoxComplement h)
      Sum.inr = id := by funext x; cases x <;> rfl
  rw [ht]
  have hb := ghostPinnedQuantumMean_field_compare (thermalExitSrc h) (thermalExitDst h) id
    (thermalExitJ h K) S (fun _ => v) g hg z
  have hs : (∑ x, |S x - (fun _ => v) x|) = ((2*r+1:ℕ):ℝ)^2 * v := by
    rw [Fintype.sum_sum_type]
    simp only [S, Sum.elim_inl, Sum.elim_inr, sub_self, abs_zero, Finset.sum_const_zero, add_zero,
      zero_sub, abs_neg, abs_of_nonneg hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Site, Fintype.card_prod, pow_two]
  rw [hs] at hb
  exact hb.trans_eq (by ring_nf)

theorem thermalExteriorCutMean_exit {r R : ℕ} (h : r < R) (K g v : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) (hDSS : criticalSquareDSS r K g) :
    thermalExteriorCutMean h K g v none ≤ K * Real.exp (2*g) *
      ∑ i : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K g v (some i) :=
  criticalQuantumShell_finite_outer (2*r+1) .free K g hK hg (criticalBoxCenter r) (criticalExitInner r)
    criticalExteriorSrc criticalExteriorDst (criticalExitExterior h) id (fun _ => K) (fun _ => v)
    (fun _ => hK) (fun _ => hv) hDSS

/-- The physical spontaneous magnetization implies the full ordered-side
Born exit inequality; finite signed-field comparison is its only external
equilibrium theorem. Neither susceptibility divergence nor a separate
hard-plus limit is assumed. -/
theorem criticalSquareExit_of_thermalOrder (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hDSS : criticalSquareDSS r K g) (hOrd : 0 < tfimThermalMagnetization K g) :
    1 ≤ K * Real.exp (2*g) * ∑ i : CriticalSquareExit r,
      criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) := by
  let E (v : ℝ) : ℝ := Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1
  have hd : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous E := by unfold E; fun_prop
    have he : E 0 = 0 := by simp [E]
    simpa only [he] using (hc.continuousAt (x := (0:ℝ))).continuousWithinAt.tendsto
  obtain ⟨Q,hQ,hQ₀⟩ := tfimThermalMagnetization_limit hK hg.le
  have heq (v : ℝ) (hv : 0 < v) : thermalInfinitePositiveField K g v = Q v :=
    tendsto_nhds_unique (thermalPositiveField_tendsto hK hg.le hv.le) (hQ v hv)
  refine criticalExit_of_approx_thermodynamic _ (fun i =>
    criticalBornCorrelation_nonneg (2*r+1) .free K g hK hg _ _) _ (by positivity)
    hOrd Q E hQ₀ hd (fun v n i => tfimLongitudinalFiniteMean _ .free K g v (criticalOuterMarked
      (criticalExteriorRadius_gt r n) i)) (fun v n i => thermalExteriorCutMean
      (criticalExteriorRadius_gt r n) K g v i) ?_ ?_ ?_
  · intro v hv i
    rw [← heq v hv]
    exact fieldMean_outerMarked_tendsto r i hK hg.le hv.le
  · intro v hv n i
    exact thermalExteriorCutMean_compare (criticalExteriorRadius_gt r n) K g v hg hv.le i
  · intro v hv n
    exact thermalExteriorCutMean_exit (criticalExteriorRadius_gt r n) K g v hK hg hv.le hDSS

end TFIMCKG
