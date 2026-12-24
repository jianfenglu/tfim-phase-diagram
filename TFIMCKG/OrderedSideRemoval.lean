module

public import TFIMCKG.OrderedQuantumPinPressure
public import TFIMCKG.EntropyKlein

/-! Longitudinal bond-deletion cost for the *quantum* pinned partition ratios. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder Classical

section Gibbs
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Peierls--Bogoliubov comparison, with arbitrary noncommuting reference and
test Hamiltonians. This follows from positivity of their true relative entropy,
not from operator monotonicity of the exponential (which is false). -/
theorem quantumLogPartition_lower_tangent (A B : Matrix I I ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    -(gibbsState A hA * (B-A)).trace.re ≤
      Real.log (partitionFunction B) - Real.log (partitionFunction A) := by
  let ρ := gibbsDensity A hA
  have hs := umegakiEntropy_gibbsDensity ρ A hA
  have hb := umegakiEntropy_gibbsDensity ρ B hB
  have hzero : umegakiEntropy ρ (gibbsDensity A hA) = 0 := umegakiEntropy_self _
  have hn := umegakiEntropy_nonneg ρ (gibbsDensity B hB)
  rw [hzero] at hs
  rw [hb] at hn
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  change -((ρ.matrix * B).trace.re - (ρ.matrix * A).trace.re) ≤ _
  linarith

omit [Nonempty I] in
private theorem faithful_trace_diag_bound (ρ : FaithfulDensityMatrix I) (V : I → ℝ)
    (C : ℝ) (hV : ∀ i, |V i| ≤ C) :
    |(ρ.matrix * Matrix.diagonal (fun i => (V i : ℂ))).trace.re| ≤ C := by
  have p (i : I) : 0 ≤ (ρ.matrix i i).re :=
    (Complex.pos_iff.mp (ρ.posDef.diag_pos (i := i))).1.le
  have s : (∑ i, (ρ.matrix i i).re) = 1 := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ ∑ i, |(ρ.matrix i i).re * V i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, (ρ.matrix i i).re * C := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul,abs_of_nonneg (p i)]
      exact mul_le_mul_of_nonneg_left (hV i) (p i))
    _ = C := by rw [← Finset.sum_mul, s, one_mul]

/-- Diagonal perturbations of size C in the longitudinal spin basis cost
at most C in log partition, even when the old Hamiltonian does not commute
with the perturbation. -/
theorem quantumLogPartition_diagonal_lipschitz (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (V : I → ℝ) (C : ℝ) (hV : ∀ i, |V i| ≤ C) :
    |Real.log (partitionFunction (A + Matrix.diagonal (fun i => (V i : ℂ)))) -
      Real.log (partitionFunction A)| ≤ C := by
  let D := Matrix.diagonal (fun i => (V i : ℂ))
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    unfold IsSelfAdjoint; funext i; simp)
  let B := A+D
  have hB : B.IsHermitian := hA.add hD
  have hlo := quantumLogPartition_lower_tangent A B hA hB
  have hhi := quantumLogPartition_lower_tangent B A hB hA
  have ha := abs_le.mp (faithful_trace_diag_bound (gibbsDensity A hA) V C hV)
  have hb := abs_le.mp (faithful_trace_diag_bound (gibbsDensity B hB) V C hV)
  change -C ≤ (gibbsState A hA * D).trace.re ∧ (gibbsState A hA * D).trace.re ≤ C at ha
  change -C ≤ (gibbsState B hB * D).trace.re ∧ (gibbsState B hB * D).trace.re ≤ C at hb
  rw [show B-A = D by dsimp [B]; abel] at hlo
  rw [show A-B = -D by dsimp [B]; abel, mul_neg, Matrix.trace_neg, Complex.neg_re] at hhi
  change |Real.log (partitionFunction B) - Real.log (partitionFunction A)| ≤ C
  exact abs_le.mpr ⟨by linarith [ha.2], by linarith [hb.1]⟩

end Gibbs

/-- Physical TFIM with exactly the specified spatial bonds deleted; no change
to the transverse field or retained bond couplings. -/
def hamiltonianWithoutBonds (L : ℕ) (b : Boundary) (K g : ℝ)
    (cut : Finset (Finset (Site L))) : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  Matrix.diagonal (fun s => ((-K * (∑ e ∈ bonds L b \ cut, ∏ x ∈ e, spin (s x)) : ℝ) : ℂ)) +
    ((-g : ℝ) : ℂ) • ∑ x : Site L, pauliX x

private def removedBondPotential {L : ℕ} (K : ℝ) (cut : Finset (Finset (Site L)))
    (s : SpinConfig (Site L)) : ℝ := K * ∑ e ∈ cut, ∏ x ∈ e, spin (s x)

theorem hamiltonianWithoutBonds_eq (L : ℕ) (b : Boundary) (K g : ℝ)
    (cut : Finset (Finset (Site L))) (hc : cut ⊆ bonds L b) :
    hamiltonianWithoutBonds L b K g cut = hamiltonian L b K g +
      Matrix.diagonal (fun s => ((K * ∑ e ∈ cut, ∏ x ∈ e, spin (s x) : ℝ) : ℂ)) := by
  unfold hamiltonianWithoutBonds hamiltonian
  rw [add_right_comm, Matrix.diagonal_add]
  congr 2
  ext s
  have hpart := Finset.sum_sdiff hc (f := fun e => ∏ x ∈ e, spin (s x))
  dsimp [bondSum]
  rw [← hpart]
  push_cast
  ring

private theorem removedBondPotential_bound {L : ℕ} (K : ℝ) (cut : Finset (Finset (Site L)))
    (s : SpinConfig (Site L)) : |removedBondPotential K cut s| ≤ |K| * cut.card := by
  dsimp [removedBondPotential]
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∑ e ∈ cut, |∏ x ∈ e, spin (s x)| := Finset.abs_sum_le_sum_abs ..
    _ = _ := by
      have hs (x : Site L) : |spin (s x)| = 1 := by cases h : s x <;> simp [spin]
      simp [Finset.abs_prod, hs]

/-- Actual cut Hamiltonian restricted to the same pin configurations. -/
def tfimPinnedPartitionWithoutBonds (L : ℕ) (b : Boundary) (K g : ℝ)
    (lo hi : Finset (Site L)) (v : Bool) (cut : Finset (Finset (Site L))) : ℝ :=
  partitionFunction ((hamiltonianWithoutBonds L b K g cut).submatrix
    (Subtype.val : FKPinnedConfig lo hi v → SpinConfig (Site L)) Subtype.val)

private theorem pinned_cut_matrix_eq (L : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L))
    (v : Bool) (cut : Finset (Finset (Site L))) (hcut : cut ⊆ bonds L b) :
    let e := Function.Embedding.subtype (fkPins lo hi v)
    (hamiltonianWithoutBonds L b K g cut).submatrix e e = tfimPinnedHamiltonian L b K g e +
      Matrix.diagonal (fun z : FKPinnedConfig lo hi v => (removedBondPotential K cut z.1 : ℂ)) := by
  dsimp only
  rw [hamiltonianWithoutBonds_eq _ _ _ _ _ hcut]
  ext x y
  by_cases h : x = y
  · subst y; simp [tfimPinnedHamiltonian,Matrix.submatrix_apply,removedBondPotential]
  · have hxy : x.val ≠ y.val := fun h' => h (Subtype.ext h')
    simp [tfimPinnedHamiltonian,Matrix.submatrix_apply,h,hxy]

/-- Deleting any collection of geometric bonds costs in log partition at
most |K| per deleted bond in either pin ensemble. -/
theorem tfimPinnedLogPartition_cost_delete_bonds (L : ℕ) (b : Boundary) (K g : ℝ)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool)
    (cut : Finset (Finset (Site L))) (hcut : cut ⊆ bonds L b) :
    |Real.log (tfimPinnedPartitionWithoutBonds L b K g lo hi v cut) -
      Real.log (tfimPinnedPartition L b K g lo hi v)| ≤ |K| * cut.card := by
  let _ : Nonempty (FKPinnedConfig lo hi v) := ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩
  let e := Function.Embedding.subtype (fkPins lo hi v)
  change |Real.log (partitionFunction ((hamiltonianWithoutBonds L b K g cut).submatrix e e)) - _| ≤ _
  rw [pinned_cut_matrix_eq L b K g lo hi v cut hcut]
  exact quantumLogPartition_diagonal_lipschitz _ ((hamiltonian_isHermitian L b K g).submatrix _)
    _ _ (fun z => removedBondPotential_bound K cut z.val)

theorem tfimPinnedPartitionWithoutBonds_pos (L : ℕ) (b : Boundary) (K g : ℝ)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool)
    (cut : Finset (Finset (Site L))) (hcut : cut ⊆ bonds L b) :
    0 < tfimPinnedPartitionWithoutBonds L b K g lo hi v cut := by
  let _ : Nonempty (FKPinnedConfig lo hi v) := ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩
  unfold tfimPinnedPartitionWithoutBonds
  apply partitionFunction_pos
  apply Matrix.IsHermitian.submatrix
  rw [hamiltonianWithoutBonds_eq L b K g cut hcut]
  apply (hamiltonian_isHermitian L b K g).add
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  unfold IsSelfAdjoint
  funext i
  simp

/-- Removing s side bonds costs at most 2|K|s in the pinned log ratio.
In particular the manuscript's s ≤ 2h geometry costs at most 4|K|h.
Pin *constraints* are not silently deleted by this statement. -/
theorem tfimPinnedLogRatio_cost_delete_bonds (L : ℕ) (b : Boundary) (K g : ℝ)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi)
    (cut : Finset (Finset (Site L))) (hcut : cut ⊆ bonds L b) :
    let p := tfimPinnedPartition L b K g lo hi
    let q := fun v => tfimPinnedPartitionWithoutBonds L b K g lo hi v cut
    |Real.log (q false / q true) - Real.log (p false / p true)| ≤ 2*|K| * cut.card := by
  dsimp only
  rw [Real.log_div (tfimPinnedPartitionWithoutBonds_pos _ _ _ _ _ _ hd false _ hcut).ne'
    (tfimPinnedPartitionWithoutBonds_pos _ _ _ _ _ _ hd true _ hcut).ne',
    Real.log_div (tfimPinnedPartition_pos _ _ _ _ _ _ hd false).ne'
    (tfimPinnedPartition_pos _ _ _ _ _ _ hd true).ne']
  have hf := abs_le.mp (tfimPinnedLogPartition_cost_delete_bonds L b K g lo hi hd false cut hcut)
  have ht := abs_le.mp (tfimPinnedLogPartition_cost_delete_bonds L b K g lo hi hd true cut hcut)
  apply abs_le.mpr
  constructor <;> linarith

/-- After deleting s bonds the positive-field quantum surface bound loses
at most 2|k₁|s in the exponent, measured for the actual cut Hamiltonian.
Neither a convergence assumption nor a probabilistic crossing estimate
is used here. -/
theorem tfimCutPinnedRatio_le_exp_of_quantumMag (H : ℕ) (g : ℝ) (hg : 0 < g)
    {k₀ k₁ : ℝ} (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k₁) (lo hi : Finset (Site (H+2)))
    (hd : Disjoint lo hi) (hbot : squarePinBottom H ⊆ lo) (htop : squarePinTop H ⊆ hi)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc k₀ k₁, ∀ x : Site (H+2),
      m < tfimPinnedQuantumMean (H+2) .free k g lo hi true (fun s => spin (s x)))
    (cut : Finset (Finset (Site (H+2)))) (hcut : cut ⊆ bonds (H+2) .free) :
    tfimPinnedPartitionWithoutBonds (H+2) .free k₁ g lo hi false cut /
      tfimPinnedPartitionWithoutBonds (H+2) .free k₁ g lo hi true cut ≤
      Real.exp (2*|k₁| * cut.card - 2*((H:ℝ)+2)*m^2*(k₁-k₀)) := by
  have hmain := tfimPinnedPartitionRatio_le_exp_of_quantumMag H g hg hk₀ hk lo hi hd hbot htop m hm hmag
  rw [← Real.log_le_iff_le_exp
    (div_pos (tfimPinnedPartition_pos _ _ _ _ _ _ hd false) (tfimPinnedPartition_pos _ _ _ _ _ _ hd true))] at hmain
  have hside := (abs_le.mp (tfimPinnedLogRatio_cost_delete_bonds (H+2) .free k₁ g lo hi hd cut hcut)).2
  rw [← Real.log_le_iff_le_exp
    (div_pos (tfimPinnedPartitionWithoutBonds_pos _ _ _ _ _ _ hd false _ hcut)
      (tfimPinnedPartitionWithoutBonds_pos _ _ _ _ _ _ hd true _ hcut))]
  linarith

end TFIMCKG
