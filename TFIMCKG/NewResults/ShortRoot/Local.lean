module

public import TFIMCKG.NewResults.ShortRoot.Convolution
public import TFIMCKG.ExteriorImaginaryTimeGrowth
public import TFIMCKG.SpinCutGeometry

/-! Volume-independent incidence bounds for the local Pauli recovery in L5788. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Each Pauli component is coupled to all three components at its site
and at both ends of each incident bond. Multiplicities are retained. -/
def shortRootIncidence (b : Boundary) (i j : Site L × Fin 3) : ℝ :=
  (if i.1 = j.1 then 1 else 0) +
    ∑ e ∈ bonds L b, if i.1 ∈ e ∧ j.1 ∈ e then (1 : ℝ) else 0

theorem shortRootIncidence_nonneg (b : Boundary) (i j : Site L × Fin 3) :
    0 ≤ shortRootIncidence b i j := by
  unfold shortRootIncidence
  positivity

theorem shortRootIncidence_symm (b : Boundary) (i j : Site L × Fin 3) :
    shortRootIncidence b i j = shortRootIncidence b j i := by
  simp only [shortRootIncidence, eq_comm, and_comm]

theorem shortRootIncidence_apply (b : Boundary) (i : Site L × Fin 3)
    (d : Site L × Fin 3 → ℝ) :
    ∑ j, shortRootIncidence b i j * d j =
      (∑ a, d (i.1, a)) +
        ∑ e ∈ (bonds L b).filter (i.1 ∈ ·), ∑ x ∈ e, ∑ a, d (x,a) := by
  simp only [shortRootIncidence, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : i.1 ∈ e
  · rw [Fintype.sum_prod_type]
    rw [ite_eq_left he, Finset.sum_comm, Finset.sum_comm (s := e)]
    simp [he, ite_mul]
  · simp [he]

theorem shortRootIncidence_row (b : Boundary) (i : Site L × Fin 3) :
    ∑ j, shortRootIncidence b i j ≤ 27 := by
  have h := shortRootIncidence_apply b i (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  rw [h]
  have hc := card_tfim_bonds_at_site_le_four b i.1
  have he : ∀ e ∈ (bonds L b).filter (i.1 ∈ ·), (e.card : ℝ) * 3 = 6 := by
    intro e h
    rw [card_bond (Finset.mem_filter.mp h).1]
    norm_num
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  linarith [show (((bonds L b).filter (i.1 ∈ ·)).card : ℝ) ≤ 4 from by exact_mod_cast hc]

theorem shortRootIncidence_col (b : Boundary) (j : Site L × Fin 3) :
    ∑ i, shortRootIncidence b i j ≤ 27 := by
  simp_rw [fun i => shortRootIncidence_symm b i j]
  exact shortRootIncidence_row b j

theorem shortRoot_shift_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Q A : Matrix n n ℂ) (s : ℝ) :
    exteriorImaginaryHalf ((2*s) • Q) A = gaussianModularAt Q A s := by
  rw [exteriorImaginaryHalf, gaussianModularAt, ← Complex.coe_smul (2*s), smul_smul, smul_smul]
  push_cast
  ring_nf

theorem shortRoot_pauli_support (x : Site L) (a : Fin 3) :
    pauliProposals L (x,a) ∈ spinCutAlgebra ({x} : Set (Site L)) := by
  fin_cases a
  · exact pauliX_mem_spinCutAlgebra rfl
  · exact pauliY_mem_spinCutAlgebra rfl
  · exact pauliZ_mem_spinCutAlgebra rfl

theorem shortRoot_pauli_shift_le (b : Boundary) {K g s : ℝ}
    (h : 10 * max |K| |g| * |s| ≤ 1/2) (i : Site L × Fin 3) :
    ‖exteriorImaginaryHalf ((2*s) • hamiltonian L b K g) (pauliProposals L i)‖ ≤ 2 := by
  rw [shortRoot_shift_eq]
  refine (exterior_tfim_imaginary_single_bound L b K g s i.1 _
    (shortRoot_pauli_support i.1 i.2) h).trans ?_
  linarith [norm_pauliProposals_spectral_le L i.1 i.2]

section Sums

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    {s : ℝ} {m : ℕ}

theorem shortRootClockDefect_zero (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R : Matrix n n ℂ) : shortRootClockDefect m Q R 0 s = 0 := by
  simpa using shortRootClockDefect_smul hm hs hQ R R 0

theorem shortRootClockDefect_sub_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A B : Matrix n n ℂ) :
    shortRootClockDefect m Q R (A - B) s ≤
      shortRootClockDefect m Q R A s + shortRootClockDefect m Q R B s := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  refine (shortRootClockDefect_add_le hm hs hQ R _ _).trans_eq ?_
  rw [shortRootClockDefect_smul hm hs hQ, norm_neg, norm_one, one_mul]

theorem shortRootClockDefect_sum_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R : Matrix n n ℂ) {ι : Type*} (u : Finset ι) (f : ι → Matrix n n ℂ) :
    shortRootClockDefect m Q R (∑ i ∈ u, f i) s ≤
      ∑ i ∈ u, shortRootClockDefect m Q R (f i) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [shortRootClockDefect_zero hm hs hQ]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (shortRootClockDefect_add_le hm hs hQ R _ _).trans (add_le_add le_rfl ih)

private theorem shortRoot_commutator_le [Nonempty n]
    (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A B : Matrix n n ℂ) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hsa : ‖exteriorImaginaryHalf ((2*s) • Q) A‖ ≤ 2)
    (hsb : ‖exteriorImaginaryHalf ((2*s) • Q) B‖ ≤ 4)
    {D : ℝ} (hda : shortRootClockDefect m Q R A s ≤ D)
    (hdb : shortRootClockDefect m Q R B s ≤ 3 * D) (c : ℝ) :
    shortRootClockDefect m Q R (((-c : ℝ) : ℂ) • B * A - A * (((-c : ℝ) : ℂ) • B)) s ≤
      |c| * (14 * D) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, shortRootClockDefect_smul hm hs hQ,
    Complex.norm_real, Real.norm_eq_abs, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (shortRootClockDefect_sub_le hm hs hQ R _ _).trans
    ((add_le_add (shortRootClockDefect_mul_le hm hs hQ R B A)
      (shortRootClockDefect_mul_le hm hs hQ R A B)).trans ?_)
  have h₁ := shortRootClockDefect_nonneg hm hs hQ R A
  have h₂ := shortRootClockDefect_nonneg hm hs hQ R B
  linarith only [hda, hdb, mul_le_mul_of_nonneg_right hb h₁, mul_le_mul_of_nonneg_right ha h₂,
    mul_le_mul_of_nonneg_left hsa h₂, mul_le_mul_of_nonneg_left hsb h₁]

end Sums

section TFIM

variable {K g s : ℝ} {m : ℕ}

private theorem shortRoot_bond_le (hm : 0 < m) (hs : 0 ≤ s)
    (hsmall : 10 * max |K| |g| * |s| ≤ 1/2) (b : Boundary)
    (R : SpinCutMatrix (Site L)) (i : Site L × Fin 3)
    (e : Finset (Site L)) (he : e ∈ bonds L b) (hi : i.1 ∈ e) :
    let d := fun A => shortRootClockDefect m (hamiltonian L b K g) R A s
    d (cutBondTerm K e * pauliProposals L i - pauliProposals L i * cutBondTerm K e) ≤
      |K| * (14 * ∑ x ∈ e, ∑ a, d (pauliProposals L (x, a))) := by
  intro d
  have hQ := hamiltonian_isHermitian L b K g
  have hn (x : Site L) (a : Fin 3) : 0 ≤ d (pauliProposals L (x,a)) :=
    shortRootClockDefect_nonneg hm hs hQ R _
  have hb (x : Site L) (hx : x ∈ e) (a : Fin 3) :
      d (pauliProposals L (x,a)) ≤ ∑ y ∈ e, ∑ j, d (pauliProposals L (y,j)) :=
    (Finset.single_le_sum (f := fun j => d (pauliProposals L (x,j)))
      (fun j _ => hn x j) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun y => ∑ j, d (pauliProposals L (y,j)))
        (fun y _ => Finset.sum_nonneg fun j _ => hn y j) hx)
  obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.mp (card_bond he)
  have hprod : spinCutBond e = pauliProposals L (x,2) * pauliProposals L (y,2) := by
    change spinCutBond e = pauliZ x * pauliZ y
    rw [hx]
    ext r t
    by_cases h : r = t <;> simp [spinCutBond, Matrix.diagonal, Matrix.mul_apply, pauliZ, hxy, h]
  have hx' := hb x (by simp [hx]) 2
  have hy' := hb y (by simp [hx]) 2
  refine shortRoot_commutator_le hm hs hQ R (pauliProposals L i) (spinCutBond e)
    (norm_pauliProposals_spectral_le L i.1 i.2) (norm_spinCutBond_spectral e).le
    (shortRoot_pauli_shift_le b hsmall i) ?_ (hb i.1 hi i.2) ?_ K
  · rw [hprod, exterior_imaginary_half_mul]
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (shortRoot_pauli_shift_le b hsmall (x,2))
      (shortRoot_pauli_shift_le b hsmall (y,2)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [hprod]
    refine (shortRootClockDefect_mul_le hm hs hQ R _ _).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (norm_pauliProposals_spectral_le L x 2) (hn y 2)
    have h₂ := mul_le_mul_of_nonneg_left (shortRoot_pauli_shift_le b hsmall (y,2)) (hn x 2)
    dsimp only [d] at *
    linarith only [h₁, h₂, hx', hy']

private theorem shortRoot_commutator_eq (b : Boundary) (K g : ℝ)
    (i : Site L × Fin 3) :
    let A := pauliProposals L i
    hamiltonian L b K g * A - A * hamiltonian L b K g =
      (cutFieldTerm g i.1 * A - A * cutFieldTerm g i.1) +
        ∑ e ∈ (bonds L b).filter (i.1 ∈ ·), (cutBondTerm K e * A - A * cutBondTerm K e) := by
  intro A
  have ha : A ∈ spinCutAlgebra ({i.1} : Set (Site L)) :=
    shortRoot_pauli_support i.1 i.2
  rw [hamiltonian_eq_spinCut_sum, add_mul, mul_add, add_sub_add_comm,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, add_comm]
  congr 1
  · apply Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)
    intro x _ hx
    have h : cutFieldTerm g x ∈ spinCutAlgebra ({x} : Set (Site L)) :=
      (spinCutAlgebra ({x} : Set (Site L))).smul_mem
        (pauliX_mem_spinCutAlgebra (x := x) (Set.mem_singleton x)) ((-g : ℝ) : ℂ)
    exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (by simp [hx]) h ha).eq
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hne
    have h : cutBondTerm K e ∈ spinCutAlgebra (e : Set (Site L)) :=
      (spinCutAlgebra (e : Set (Site L))).smul_mem
        (spinCutBond_mem (e := e) (Set.Subset.rfl)) ((-K : ℝ) : ℂ)
    have hi : i.1 ∉ e := fun hi => hne (Finset.mem_filter.mpr ⟨he,hi⟩)
    exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (by simp [hi]) h ha).eq

/-- The commutator matrix for all proposals has both row and column
bounds 14 × 27 × max(|K|,|g|), uniformly in the side length. -/
theorem shortRootClockDefect_comm_le (hm : 0 < m) (hs : 0 ≤ s)
    (hsmall : 10 * max |K| |g| * |s| ≤ 1/2) (b : Boundary)
    (R : SpinCutMatrix (Site L)) (i : Site L × Fin 3) :
    let Q := hamiltonian L b K g
    let A := pauliProposals L i
    let d := fun B => shortRootClockDefect m Q R B s
    d (Q * A - A * Q) ≤
      (14 * max |K| |g|) * ∑ j, shortRootIncidence b i j * d (pauliProposals L j) := by
  intro Q A d
  have hQ := hamiltonian_isHermitian L b K g
  have hn (x : Site L) (a : Fin 3) : 0 ≤ d (pauliProposals L (x,a)) :=
    shortRootClockDefect_nonneg hm hs hQ R _
  have hb (a : Fin 3) : d (pauliProposals L (i.1,a)) ≤ ∑ j, d (pauliProposals L (i.1,j)) :=
    Finset.single_le_sum (f := fun j => d (pauliProposals L (i.1,j)))
      (fun j _ => hn i.1 j) (Finset.mem_univ a)
  rw [shortRoot_commutator_eq b K g i, shortRootIncidence_apply b i
    (fun j => d (pauliProposals L j)), mul_add]
  refine (shortRootClockDefect_add_le hm hs hQ R _ _).trans (add_le_add ?_ ?_)
  · have ht := shortRoot_pauli_shift_le b hsmall (i.1,0)
    have h₀ := hn i.1 0
    refine (shortRoot_commutator_le hm hs hQ R A (pauliProposals L (i.1,0))
      (norm_pauliProposals_spectral_le L i.1 i.2) (norm_pauliProposals_spectral_le L i.1 0)
      (shortRoot_pauli_shift_le b hsmall i) (ht.trans (by norm_num))
      (hb i.2) (by change d _ ≤ _; linarith only [hb 0, h₀]) g).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun j _ => hn i.1 j)) (by norm_num)
  · refine (shortRootClockDefect_sum_le hm hs hQ R _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp he
    refine (shortRoot_bond_le hm hs hsmall b R i e he hi).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ => hn x a)) (by norm_num)

end TFIM

end TFIMCKG
