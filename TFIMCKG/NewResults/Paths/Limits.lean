module

public import TFIMCKG.NewResults.Paths.Slice
public import TFIMCKG.NewResults.Paths.Record
public import TFIMCKG.NewResults.Schatten.Root
public import TFIMCKG.NewResults.Rods.PairPositive
import TFIMCKG.OrderedTrotterLimit
import TFIMCKG.ExteriorTiltedRegisterGapBridge

/-! Fixed-volume limits for Appendix L.3.1, pp. 161–162, L5897–5903 and L5914.
Here `N` counts the steps in a segment, so the manuscript's mesh has `M = 2*m*N`.
Only the transfer is discretized. The prefactor and the input root remain exact. -/

public section

namespace TFIMCKG

open Filter NormedSpace
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
  ContinuousFunctionalCalculus

variable (L : ℕ) (b : Boundary) (K : ℝ)

/-- One segment with arbitrary real time and transverse-first product order. -/
theorem meshSlice_pow_tendsto (g s : ℝ) :
    Tendsto (fun N : ℕ => meshSlice L b K g (s / (N : ℝ)) ^ N) atTop
      (𝓝 (exp ((-s) • hamiltonian L b K g))) := by
  let X := (g : ℂ) • ∑ i : Site L, pauliX i
  let D : SpinCutMatrix (Site L) := Matrix.diagonal (fun r => ((K * bondSum b r : ℝ) : ℂ))
  have h := tendsto_lieTrotter_exp (s • X) (s • D)
  have hadd : X + D = -hamiltonian L b K g := meshSlice_generators_eq_neg_hamiltonian L b K g
  rw [← smul_add, hadd, smul_neg, ← neg_smul] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [meshSlice, X, D, Nat.cast_add, Nat.cast_one, smul_smul, ← div_eq_inv_mul] using h

/-- The exact prefactor cancels the segment in the limit, giving the physical
input after taking the `m`-th power of its short root. -/
theorem meshMark_total_tendsto (g : ℝ) {m : ℕ} (hm : 0 < m)
    {Y : SpinCutMatrix (Site L)} (hY : Y.PosSemidef) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let s := (2 * (m : ℝ))⁻¹
    let X := (Y^2)^s
    let E := exp (s • hamiltonian L b K g)
    Tendsto (fun N : ℕ => (X * (E * meshSlice L b K g (s / (N : ℝ)) ^ N))^m)
      atTop (𝓝 Y) := by
  intro s X E
  have h := (((meshSlice_pow_tendsto L b K g s).const_mul E).const_mul X).pow m
  have he : E * exp ((-s) • hamiltonian L b K g) = 1 := by
    rw [neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • hamiltonian L b K g)).neg_right,
      add_neg_cancel, exp_zero]
  rwa [he, mul_one, show X^m = Y from (schattenEven_unit_root hY hn hm).1] at h

/-- Empty-record variation converges to the physical Hilbert–Schmidt norm. -/
theorem meshMark_variation_empty_tendsto (g : ℝ) {m : ℕ} (hm : 0 < m)
    {Y : SpinCutMatrix (Site L)} (hY : Y.PosSemidef) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let s := (2 * (m : ℝ))⁻¹
    let X := (Y^2)^s
    let E := exp (s • hamiltonian L b K g)
    Tendsto (fun N : ℕ => signedMeshVariation m X
      (meshMark (N := N) ∅ E (meshSlice L b K g (s / (N : ℝ))))) atTop (𝓝 1) := by
  intro s X E
  simp only [meshMark_variation_empty, ← hn]
  exact (((gaussianVectorizeEquiv _).toLinearMap.continuous_of_finiteDimensional.tendsto Y).comp
    (meshMark_total_tendsto L b K g hm hY hn)).norm

/-- The empty record costs at most two on every sufficiently fine mesh. -/
theorem meshMark_variation_empty_eventually_le_two (g : ℝ) {m : ℕ} (hm : 0 < m)
    {Y : SpinCutMatrix (Site L)} (hY : Y.PosSemidef) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let s := (2 * (m : ℝ))⁻¹
    let X := (Y^2)^s
    let E := exp (s • hamiltonian L b K g)
    ∀ᶠ N : ℕ in atTop, signedMeshVariation m X
      (meshMark (N := N) ∅ E (meshSlice L b K g (s / (N : ℝ)))) ≤ 2 := by
  exact ((meshMark_variation_empty_tendsto L b K g hm hY hn).eventually_lt_const
    one_lt_two).mono fun _ h => h.le

/-- The unmarked transfer through `m` segments converges to the half-period kernel. -/
theorem meshSlice_half_tendsto (g : ℝ) {m : ℕ} (hm : 0 < m) :
    let s := (2 * (m : ℝ))⁻¹
    Tendsto (fun N : ℕ => (meshSlice L b K g (s / (N : ℝ)) ^ N)^m) atTop
      (𝓝 (exp (-((1 / 2 : ℝ) • hamiltonian L b K g)))) := by
  intro s
  have h := (meshSlice_pow_tendsto L b K g s).pow m
  have hs : (m : ℝ) * s = 1 / 2 := by unfold s; field_simp
  rwa [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_neg, hs, neg_smul] at h

variable {g : ℝ}

/-- The physical denominator is strictly positive, and the scalar normalization
of the Gibbs square root cancels from the ratio. -/
theorem meshSlice_flip_ratio_tendsto (hg : 0 < g) {m : ℕ} (hm : 0 < m) (i : Site L)
    (y x : SpinConfig (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let U := fun N : ℕ => (meshSlice L b K g (s / (N : ℝ)) ^ N)^m
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    Tendsto (fun N => U N (flip i y) x / U N y x) atTop (𝓝 (S (flip i y) x / S y x)) := by
  intro s U S
  let H := exp (-((1 / 2 : ℝ) • hamiltonian L b K g))
  have hH (z : SpinConfig (Site L)) : Tendsto (fun N => U N z x) atTop (𝓝 (H z x)) :=
    ((continuous_id.matrix_elem z x).tendsto H).comp (meshSlice_half_tendsto L b K g hm)
  have hpos : 0 < H y x := tfim_exp_neg_hamiltonian_apply_pos L b K hg (by norm_num) y x
  have hZ := partitionFunction_pos _ (hamiltonian_isHermitian L b K g)
  have hc : (((Real.sqrt (partitionFunction (hamiltonian L b K g)))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hZ)).ne'
  dsimp only [S]
  rw [exterior_tilt_gibbs_sqrt_cfc, gibbsSqrt, gibbsWeight, Matrix.smul_apply,
    Matrix.smul_apply, Complex.real_smul, Complex.real_smul, mul_div_mul_left _ _ hc]
  exact (hH (flip i y)).div (hH y) hpos.ne'

private theorem tendsto_hadamard_of_entries {n : Type*} {F Y : ℕ → Matrix n n ℂ}
    {A B : Matrix n n ℂ} (hF : ∀ y x, Tendsto (fun N => F N y x) atTop (𝓝 (A y x)))
    (hY : Tendsto Y atTop (𝓝 B)) :
    Tendsto (fun N => F N ⊙ Y N) atTop (𝓝 (A ⊙ B)) := by
  apply tendsto_pi_nhds.mpr
  intro y
  apply tendsto_pi_nhds.mpr
  intro x
  exact (hF y x).mul (((continuous_id.matrix_elem y x).tendsto B).comp hY)

/-- Fixed-volume passage to the left side of (L.12), L5914. Both the total
matrix and the unmarked flip ratio vary with the mesh. -/
theorem meshMark_terminal_flip_tendsto (hg : 0 < g) {m : ℕ} (hm : 0 < m)
    {Y : SpinCutMatrix (Site L)} (hY : Y.PosSemidef) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1)
    (i : Site L) :
    let s := (2 * (m : ℝ))⁻¹
    let X := (Y^2)^s
    let E := exp (s • hamiltonian L b K g)
    let T := fun N : ℕ => meshSlice L b K g (s / (N : ℝ))
    let Z := fun N => (X * (E * T N ^ N))^m
    let U := fun N => (T N ^ N)^m
    let F := fun N => Matrix.of fun y x => U N (flip i y) x / U N y x
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let G := Matrix.of fun y x => S (flip i y) x / S y x
    Tendsto (fun N => ‖gaussianVectorizeEquiv _ (pauliX i * Z N - F N ⊙ Z N)‖)
      atTop (𝓝 ‖gaussianVectorizeEquiv _ (pauliX i * Y - G ⊙ Y)‖) := by
  intro s X E T Z U F S G
  have hZ : Tendsto Z atTop (𝓝 Y) := meshMark_total_tendsto L b K g hm hY hn
  have hF : Tendsto (fun N => F N ⊙ Z N) atTop (𝓝 (G ⊙ Y)) :=
    tendsto_hadamard_of_entries (F := F) (A := G) (meshSlice_flip_ratio_tendsto L b K hg hm i) hZ
  have hd := (hZ.const_mul (pauliX i)).sub hF
  exact (((gaussianVectorizeEquiv _).toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
    hd).norm

end TFIMCKG
