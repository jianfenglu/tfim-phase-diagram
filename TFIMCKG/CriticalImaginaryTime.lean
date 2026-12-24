module
public import TFIMCKG.OrderedTrotterLimit

/-! The trace-level moving-time Trotter limit with two insertions, on the
physical spin matrices and with the exact partition normalization. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology Matrix Matrix.Norms.Operator

/-- Both segment lengths use the same mesh as the partition function.
The observation slice may move with the mesh. -/
theorem tfimTrotter_twoInsertionTrace_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (A B : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (k : ℕ → ℕ) (u : ℝ) (hk : ∀ n, k n ≤ n+1)
    (ht : Tendsto (fun n : ℕ => (k n : ℝ) * ((n : ℝ)+1)⁻¹) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ =>
      ((tfimTrotterTransfer L n b K g ^ (n+1-k n)) * A *
        (tfimTrotterTransfer L n b K g ^ (k n)) * B).trace.re /
        (tfimTrotterFiniteWeight L n b K g).trace.re)
      atTop (𝓝 (((exp ((1-u) • (-hamiltonian L b K g))) * A *
        (exp (u • (-hamiltonian L b K g))) * B).trace.re /
        partitionFunction (hamiltonian L b K g))) := by
  let Q := hamiltonian L b K g
  have hr : Tendsto (fun n : ℕ => ((n+1-k n : ℕ) : ℝ) * ((n : ℝ)+1)⁻¹)
      atTop (𝓝 (1-u)) := by
    refine (tendsto_const_nhds.sub ht).congr fun n => ?_
    rw [Nat.cast_sub (hk n), Nat.cast_add, Nat.cast_one]
    field_simp
  have ht₁ := tfimTrotterTransfer_pow_varying_steps_tendsto L b K g
    (fun n => n+1-k n) (1-u) (fun _ => Nat.sub_le _ _) hr
  have ht₂ := tfimTrotterTransfer_pow_varying_steps_tendsto L b K g k u hk ht
  have htr : Continuous (fun A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  have hn := htr.continuousAt.tendsto.comp
    (((ht₁.mul (tendsto_const_nhds (x := A))).mul ht₂).mul
      (tendsto_const_nhds (x := B)))
  have hd := htr.continuousAt.tendsto.comp (tfimTrotterFiniteWeight_tendsto L b K g)
  exact hn.div hd (partitionFunction_pos Q (hamiltonian_isHermitian L b K g)).ne'

end TFIMCKG
