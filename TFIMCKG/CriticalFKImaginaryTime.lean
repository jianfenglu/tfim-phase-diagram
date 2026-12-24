module
public import TFIMCKG.CriticalMarkedPaths
public import TFIMCKG.CriticalMeshAverage
public import TFIMCKG.CriticalSeamCorrelation

/-! Exact marked FK correlations and their two-insertion quantum trace,
with the mesh normalization used in the critical shell argument. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace MeasureTheory
open scoped Topology BigOperators Matrix Matrix.Norms.Operator Classical Interval

noncomputable def fkCriticalMeshCorrelation (L n : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (k : Fin (n+1)) : ℝ :=
  fkFreeAverage (fkTrotterSrc (M := n) (b := b)) fkTrotterDst (fkTrotterCoupling K g)
    (fun a => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst a (x,0) (y,k) then 1 else 0)

noncomputable def tfimCriticalTraceCorrelation (L : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (u : ℝ) : ℝ :=
  let Q := hamiltonian L b K g
  ((exp ((1-u) • (-Q))) * pauliZ x * (exp (u • (-Q))) * pauliZ y).trace.re /
    partitionFunction Q

theorem fkCriticalMeshCorrelation_eq_trace (L n : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (x y : Site L) (k : Fin (n+1)) :
    fkCriticalMeshCorrelation L n b K g x y k =
      ((tfimTrotterTransfer L n b K g ^ (n+1-k.val)) * pauliZ x *
        (tfimTrotterTransfer L n b K g ^ k.val) * pauliZ y).trace.re /
      (tfimTrotterFiniteWeight L n b K g).trace.re := by
  classical
  let T := tfimTrotterTransfer L n b K g
  let src := fkTrotterSrc (L := L) (M := n) (b := b)
  let dst := fkTrotterDst (L := L) (M := n) (b := b)
  let J : FKTrotterEdge L n b → ℝ := fkTrotterCoupling K g
  let F : (FKTrotterVertex L n → Bool) → ℝ := fun s => spin (s (x,0)) * spin (s (y,k))
  let c := tfimTrotterLinkConstant L n g ^ (n+1)
  have hc : c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')
  have htr : (T ^ (n+1-k.val) * pauliZ x * T ^ k.val * pauliZ y).trace =
      (T ^ k.val * pauliZ y * T ^ (n+1-k.val) * pauliZ x).trace := by
    simpa only [mul_assoc] using Matrix.trace_mul_comm (T ^ (n+1-k.val) * pauliZ x)
      (T ^ k.val * pauliZ y)
  have hp (z : Site L) : pauliZ z = Matrix.diagonal
      (fun s : SpinConfig (Site L) => (spin (s z) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [pauliZ, hij]
  have hnum : (T ^ (n+1-k.val) * pauliZ x * T ^ k.val * pauliZ y).trace.re =
      c * ∑ s, F s * fkSpinWeight src dst J s := by
    rw [htr]
    simp only [hp]
    rw [matrixCyclic_marked_trace T _ _ n k, Complex.re_sum]
    simp_rw [show T = tfimTrotterTransfer L n b K g from rfl,
      tfimTrotterTraceProduct_eq_spinWeight L n b K g hg,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (fkTrotterTrajectoryEquiv L n)
    intro w
    dsimp only [c, F, fkTrotterTrajectoryEquiv, src, dst, J, Equiv.coe_fn_mk]
    ring
  change _ = (T ^ (n+1-k.val) * pauliZ x * T ^ k.val * pauliZ y).trace.re / _
  rw [hnum, tfimTrotterFiniteWeight_trace_eq_spinPartition L n b K g hg]
  change _ = (c * _) / (c * _)
  rw [mul_div_mul_left _ _ hc]
  have hj := (fkFreeSpin_twoPoint_eq_connection src dst J (x,0) (y,k)).symm
  change fkFreeAverage src dst J _ = _
  rw [hj]
  unfold fkTrotterSpinPartition fkTrotterSpinWeight
  congr 1 <;> apply Finset.sum_congr (by ext i; simp) <;> intro i _ <;> rfl

theorem fkCriticalMeshCorrelation_mem_unit (L n : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (k : Fin (n+1)) :
    fkCriticalMeshCorrelation L n b K g x y k ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let src := fkTrotterSrc (L := L) (M := n) (b := b)
  let dst := fkTrotterDst (L := L) (M := n) (b := b)
  let J : FKTrotterEdge L n b → ℝ := fkTrotterCoupling K g
  let F (a : FKTrotterEdge L n b → Bool) : ℝ :=
    if fkIntrinsicConnected src dst a (x,0) (y,k) then 1 else 0
  have hJ : ∀ e, 0 ≤ J e := fkTrotterCoupling_nonneg hK hg
  have hw := fkFreeBondMarginal_nonneg src dst J hJ
  have hZ := fkFreePartition_pos src dst J hJ
  change fkFreeAverage src dst J F ∈ _
  unfold fkFreeAverage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hw a) (by dsimp [F]; split <;> norm_num)) hZ.le
  · apply (div_le_one hZ).mpr
    unfold fkFreePartition
    exact Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (hw a) (by dsimp [F]; split <;> norm_num)

private theorem fkCriticalRightTime_lt {u : ℝ} (hu : u ≤ 1) (n : ℕ) :
    criticalRightMeshTime (n+1) u < n+1 := by
  have hceil : ⌈((n+1 : ℕ) : ℝ) * u⌉₊ ≤ n+1 :=
    Nat.ceil_le.2 (mul_le_of_le_one_right (by positivity) hu)
  unfold criticalRightMeshTime
  omega

set_option maxHeartbeats 1500000 in
/-- Passing the time average of the actual finite FK connectivity directly
to the quantum trace does not require constructing a continuum FK measure. -/
theorem fkCriticalMeshAverage_tendsto_trace (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹ *
      ∑ k : Fin (n+1), fkCriticalMeshCorrelation L n b K g x y k)
      atTop (𝓝 (∫ u in (0 : ℝ)..1, tfimCriticalTraceCorrelation L b K g x y u)) := by
  let f (n j : ℕ) : ℝ := if hj : j < n+1 then
    fkCriticalMeshCorrelation L n b K g x y ⟨j, hj⟩ else 0
  have hbound (n j : ℕ) (hj : j < n+1) : ‖f n j‖ ≤ 1 := by
    have h := fkCriticalMeshCorrelation_mem_unit L n b K g hK hg x y ⟨j, hj⟩
    dsimp only [f]
    rw [dite_eq_left hj, Real.norm_of_nonneg h.1]
    exact h.2
  have ht (u : ℝ) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
      Tendsto (fun n : ℕ => f n (criticalRightMeshTime (n+1) u))
        atTop (𝓝 (tfimCriticalTraceCorrelation L b K g x y u)) := by
    have ht₀ := tfimTrotter_twoInsertionTrace_tendsto L b K g (pauliZ x) (pauliZ y)
      (fun n => criticalRightMeshTime (n+1) u) u
      (fun n => (fkCriticalRightTime_lt hu.2 n).le)
      (criticalRightMeshTime_tendsto hu.1.le)
    apply ht₀.congr
    intro n
    let j : Fin (n+1) := ⟨criticalRightMeshTime (n+1) u, fkCriticalRightTime_lt hu.2 n⟩
    refine (fkCriticalMeshCorrelation_eq_trace L n b K g hg x y j).symm.trans ?_
    change fkCriticalMeshCorrelation L n b K g x y j = f n j.val
    dsimp only [f]
    rw [dite_eq_left j.isLt]
  refine (criticalMeshAverage_tendsto f _ 1 hbound ht).congr fun n => ?_
  apply congrArg (fun x : ℝ => ((n : ℝ)+1)⁻¹ * x)
  rw [← Fin.sum_univ_eq_sum_range (f n) (n+1)]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

end TFIMCKG
