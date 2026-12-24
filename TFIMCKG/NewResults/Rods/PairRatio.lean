module

public import TFIMCKG.NewResults.Rods.PairPositive
import all TFIMCKG.NewResults.Rods.PairPositive
import TFIMCKG.ClassicalSpinFlipBound
import TFIMCKG.ExteriorTiltedRegisterGapBridge
import TFIMCKG.OrderedTrotterKernel

/-!
# Uniform ratio of Gibbs kernel entries under an endpoint flip

Appendix L.2.7, p. 161, L5880. Averaging the diagonal potential over one
spin flip removes the incident interactions. The remaining potential is
invariant at that site, so its transverse field exponentiates separately.
-/

public section

namespace TFIMCKG

open NormedSpace
open scoped Matrix ComplexOrder

section Comparison

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exp_scalar_add_apply_re (t : ℝ) (A : Matrix n n ℂ) (i j : n) :
    (exp (algebraMap ℝ (Matrix n n ℂ) t + A) i j).re = Real.exp t * (exp A i j).re := by
  have he : exp (algebraMap ℝ (Matrix n n ℂ) t) = Real.exp t • (1 : Matrix n n ℂ) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]
    rfl
  rw [Matrix.exp_add_of_commute _ _ (Algebra.commutes t A), he, Matrix.smul_mul,
    one_mul, Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]

/-- Compare real potentials after translating both generators by the same
scalar, which makes every entry nonnegative. -/
private theorem exp_diagonal_add_apply_re_bounds {A : Matrix n n ℂ}
    (hA : ∀ i j, 0 ≤ A i j) {d e : n → ℝ} {c : ℝ} (hde : ∀ s, d s ≤ c + e s) (i j : n) :
    0 ≤ (exp (Matrix.diagonal (fun s => (d s : ℂ)) + A) i j).re ∧
    (exp (Matrix.diagonal (fun s => (d s : ℂ)) + A) i j).re ≤
      Real.exp c * (exp (Matrix.diagonal (fun s => (e s : ℂ)) + A) i j).re := by
  obtain ⟨r, hr⟩ := (Set.finite_range d).bddBelow
  let R := algebraMap ℝ (Matrix n n ℂ) (-r)
  let C := algebraMap ℝ (Matrix n n ℂ) c
  let D := Matrix.diagonal (fun s => (d s : ℂ))
  let E := Matrix.diagonal (fun s => (e s : ℂ))
  have hn (s t : n) : 0 ≤ (R + (D + A)) s t := by
    rw [← add_assoc, Matrix.add_apply]
    refine add_nonneg ?_ (hA s t)
    dsimp only [R, D]
    rw [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    by_cases h : s = t
    · subst t
      rw [Matrix.one_apply_eq, Complex.real_smul, mul_one, Matrix.diagonal_apply_eq,
        ← Complex.ofReal_add, Complex.zero_le_real, add_comm, ← sub_eq_add_neg, sub_nonneg]
      exact hr (Set.mem_range_self s)
    · simp [h]
  have hle (s t : n) : (R + (D + A)) s t ≤ (R + (C + (E + A))) s t := by
    rw [← add_assoc C, Matrix.add_apply, Matrix.add_apply R]
    apply add_le_add_right
    rw [Matrix.add_apply, Matrix.add_apply]
    apply add_le_add_left
    dsimp only [D, E, C]
    rw [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    by_cases h : s = t
    · subst t
      rw [Matrix.one_apply_eq, Complex.real_smul, mul_one, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq, ← Complex.ofReal_add, Complex.real_le_real]
      exact hde s
    · simp [h]
  have h₁ := (Complex.le_def.mp (exp_apply_le_of_nonneg (A := 0)
    (fun _ _ => le_rfl) hn i j)).1
  have h₂ := (Complex.le_def.mp (exp_apply_le_of_nonneg hn hle i j)).1
  dsimp only [R, C] at h₁ h₂
  rw [exp_zero, exp_scalar_add_apply_re] at h₁
  rw [exp_scalar_add_apply_re, exp_scalar_add_apply_re, exp_scalar_add_apply_re] at h₂
  have hid : 0 ≤ ((1 : Matrix n n ℂ) i j).re := by
    rw [Matrix.one_apply]
    split <;> simp
  exact ⟨nonneg_of_mul_nonneg_right (hid.trans h₁) (Real.exp_pos _),
    le_of_mul_le_mul_left h₂ (Real.exp_pos _)⟩

end Comparison

section Transverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem transverse_sum_apply_nonneg {t : ℝ} (ht : 0 < t) (F : Finset ι)
    (s r : SpinConfig ι) : 0 ≤ ((t : ℂ) • ∑ j ∈ F, pauliX j) s r := by
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  refine mul_nonneg (Complex.zero_le_real.mpr ht.le) (Finset.sum_nonneg ?_)
  intro i _
  unfold pauliX
  split
  · exact zero_le_one
  · exact le_rfl

private theorem pauliX_commute_diagonal_add (i : ι) {d : SpinConfig ι → ℝ}
    (hd : ∀ s, d (flip i s) = d s) (t : ℝ) (F : Finset ι) :
    Commute (pauliX i)
      (Matrix.diagonal (fun s => (d s : ℂ)) + (t : ℂ) • ∑ j ∈ F, pauliX j) := by
  apply Commute.add_right
  · apply Matrix.ext
    intro s r
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : s = flip i r
    · simp [h, hd, pauliX]
    · simp [h, pauliX]
  · exact (Commute.sum_right F pauliX (pauliX i) fun j _ => pauliX_commute i j).smul_right _

private theorem sinh_cosh_swap_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (b : ℝ) :
    Real.cosh t * b + Real.sinh t * a ≤
      (Real.cosh t / Real.sinh t) * (Real.cosh t * a + Real.sinh t * b) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sinh_pos_iff.mpr ht)]
  linarith only [congrArg (· * a) (Real.cosh_sq_sub_sinh_sq t), ha]

/-- At a site where the potential is flip-invariant, flipping the row
interchanges the two coefficients in the single-site transfer factor. -/
private theorem exp_flip_row_le (i : ι) {d : SpinConfig ι → ℝ}
    (hd : ∀ s, d (flip i s) = d s) {t : ℝ} (ht : 0 < t) (y x : SpinConfig ι) :
    let B := Matrix.diagonal (fun s => (d s : ℂ)) + (t : ℂ) • ∑ j : ι, pauliX j
    (exp B (flip i y) x).re ≤ (Real.cosh t / Real.sinh t) * (exp B y x).re := by
  intro B
  let F := Finset.univ.erase i
  let D := Matrix.diagonal (fun s => (d s : ℂ))
  let A := (t : ℂ) • ∑ j ∈ F, pauliX j
  have ha : 0 ≤ (exp (D + A) y x).re :=
    (exp_diagonal_add_apply_re_bounds (transverse_sum_apply_nonneg ht F)
      (d := d) (e := d) (c := 0) (fun _ => by rw [zero_add]) y x).1
  have hsplit : B = (t : ℂ) • pauliX i + (D + A) := by
    dsimp only [B, A, D, F]
    rw [← Finset.add_sum_erase Finset.univ pauliX (Finset.mem_univ i),
      smul_add, add_left_comm]
  have hc := (pauliX_commute_diagonal_add i hd t F).smul_left (t : ℂ)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hc, pauliX_exp_smul,
    add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliX_mul_apply,
    flip_flip, Complex.add_re, Complex.re_ofReal_mul]
  exact sinh_cosh_swap_le ht ha _

omit [Fintype ι] in
private theorem eq_or_flip_of_agree (i : ι) {s r : SpinConfig ι}
    (h : ∀ j, j ≠ i → s j = r j) : s = r ∨ s = flip i r := by
  by_cases hi : s i = r i
  · left
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · exact h j hj
  · right
    funext j
    by_cases hj : j = i
    · subst j
      rw [flip_apply_same]
      exact Bool.eq_not_of_ne hi
    · rw [flip_apply_ne hj]
      exact h j hj

/-- A simultaneous flip of the two endpoints leaves the cut kernel unchanged,
so a single factor of the hyperbolic cotangent controls all four entries. -/
private theorem exp_pair_le_of_flip_invariant (i : ι) {d : SpinConfig ι → ℝ}
    (hd : ∀ s, d (flip i s) = d s) {t : ℝ} (ht : 0 < t) {y' x' y x : SpinConfig ι}
    (hy : ∀ j, j ≠ i → y' j = y j) (hx : ∀ j, j ≠ i → x' j = x j) :
    let B := Matrix.diagonal (fun s => (d s : ℂ)) + (t : ℂ) • ∑ j : ι, pauliX j
    (exp B y' x').re ≤ (Real.cosh t / Real.sinh t) * (exp B y x).re := by
  intro B
  have hc : Commute (pauliX i) B := pauliX_commute_diagonal_add i hd t Finset.univ
  have hmove (s r : SpinConfig ι) : exp B s (flip i r) = exp B (flip i s) r := by
    rw [← mul_pauliX_apply (exp B) i s r, ← pauliX_mul_apply (exp B) i s r, hc.exp_right.eq]
  have hn : 0 ≤ (exp B y x).re :=
    (exp_diagonal_add_apply_re_bounds (transverse_sum_apply_nonneg ht Finset.univ)
      (d := d) (e := d) (c := 0) (fun _ => by rw [zero_add]) y x).1
  have hself := le_mul_of_one_le_left hn
    ((one_le_div (Real.sinh_pos_iff.mpr ht)).mpr (Real.sinh_lt_cosh t).le)
  have hflip := exp_flip_row_le i hd ht y x
  rcases eq_or_flip_of_agree i hy with rfl | rfl <;>
    rcases eq_or_flip_of_agree i hx with rfl | rfl
  · exact hself
  · rw [hmove]
    exact hflip
  · exact hflip
  · rw [hmove, flip_flip]
    exact hself

private theorem exp_pair_le_of_bounded_perturbation (i : ι) {d e : SpinConfig ι → ℝ}
    (he : ∀ s, e (flip i s) = e s) {c : ℝ} (hde : ∀ s, |d s - e s| ≤ c)
    {t : ℝ} (ht : 0 < t) {y' x' y x : SpinConfig ι}
    (hy : ∀ j, j ≠ i → y' j = y j) (hx : ∀ j, j ≠ i → x' j = x j) :
    let M := Matrix.diagonal (fun s => (d s : ℂ)) + (t : ℂ) • ∑ j : ι, pauliX j
    (exp M y' x').re ≤ Real.exp (c + c) * (Real.cosh t / Real.sinh t) * (exp M y x).re := by
  intro M
  let B := Matrix.diagonal (fun s => (e s : ℂ)) + (t : ℂ) • ∑ j : ι, pauliX j
  have hA := transverse_sum_apply_nonneg ht (Finset.univ : Finset ι)
  have h₁ (s) : d s ≤ c + e s := sub_le_iff_le_add.mp (abs_le.mp (hde s)).2
  have h₂ (s) : e s ≤ c + d s := by
    rw [← sub_le_iff_le_add, ← neg_sub]
    exact neg_le.mp (abs_le.mp (hde s)).1
  have hp : 0 ≤ Real.cosh t / Real.sinh t :=
    (div_pos (Real.cosh_pos t) (Real.sinh_pos_iff.mpr ht)).le
  calc
    _ ≤ Real.exp c * (exp B y' x').re :=
      (exp_diagonal_add_apply_re_bounds hA h₁ y' x').2
    _ ≤ Real.exp c * ((Real.cosh t / Real.sinh t) * (exp B y x).re) :=
      mul_le_mul_of_nonneg_left (exp_pair_le_of_flip_invariant i he ht hy hx) (Real.exp_pos _).le
    _ ≤ Real.exp c * ((Real.cosh t / Real.sinh t) * (Real.exp c * (exp M y x).re)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_diagonal_add_apply_re_bounds hA h₂ y x).2 hp) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

end Transverse

/-- Uniform bound on the ratio of half-period kernel entries after changing
either or both endpoint bits at one site. -/
@[expose] noncomputable def tfimPairRatioBound (K g : ℝ) : ℝ :=
  Real.exp (4 * |K|) * (Real.cosh (g / 2) / Real.sinh (g / 2))

theorem tfimPairRatioBound_pos (K : ℝ) {g : ℝ} (hg : 0 < g) :
    0 < tfimPairRatioBound K g :=
  mul_pos (Real.exp_pos _) (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (half_pos hg)))

variable (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}

private theorem tfim_half_kernel_pair_le (hg : 0 < g) (i : Site L)
    {y' x' y x : SpinConfig (Site L)}
    (hy : ∀ j, j ≠ i → y' j = y j) (hx : ∀ j, j ≠ i → x' j = x j) :
    let M := -((1 / 2 : ℝ) • hamiltonian L b K g)
    (exp M y' x').re ≤ tfimPairRatioBound K g * (exp M y x).re := by
  intro M
  let d := fun s : SpinConfig (Site L) => (1 / 2 : ℝ) * (K * bondSum b s)
  let e := fun s => (d s + d (flip i s)) / 2
  have he (s) : e (flip i s) = e s := by
    dsimp only [e]
    rw [flip_flip, add_comm]
  have hde (s) : |d s - e s| ≤ 2 * |K| := by
    rw [show d s - e s = K / 4 * (bondSum b s - bondSum b (flip i s)) by
      dsimp only [d, e]
      ring, abs_mul, abs_sub_comm]
    calc
      _ ≤ |K / 4| * 8 :=
        mul_le_mul_of_nonneg_left (abs_bondSum_flip_sub b i s) (abs_nonneg _)
      _ = 2 * |K| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have hM : M = Matrix.diagonal (fun s => (d s : ℂ)) +
      ((g / 2 : ℝ) : ℂ) • ∑ j : Site L, pauliX j := by
    dsimp only [M, d]
    rw [hamiltonian, smul_add, neg_add, show g / 2 = 1 / 2 * g by ring]
    congr 1
    · apply Matrix.ext
      intro s r
      by_cases h : s = r <;> simp [h, Complex.real_smul]
    · apply Matrix.ext
      intro s r
      simp only [Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
  rw [hM, tfimPairRatioBound, show 4 * |K| = 2 * |K| + 2 * |K| by ring]
  exact exp_pair_le_of_bounded_perturbation i he hde (half_pos hg) hy hx

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Appendix L, p. 161, L5880. Any two entries of the Gibbs square root
with all other endpoint pairs fixed are comparable, uniformly in the size
and boundary condition. -/
theorem tfim_sqrt_gibbsDensity_pair_le (hg : 0 < g) (i : Site L)
    {y' x' y x : SpinConfig (Site L)}
    (hy : ∀ j, j ≠ i → y' j = y j) (hx : ∀ j, j ≠ i → x' j = x j) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    (S y' x').re ≤ tfimPairRatioBound K g * (S y x).re := by
  dsimp only
  rw [exterior_tilt_gibbs_sqrt_cfc, gibbsSqrt, gibbsWeight, Matrix.smul_apply,
    Matrix.smul_apply, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_left_comm (tfimPairRatioBound K g)]
  exact mul_le_mul_of_nonneg_left (tfim_half_kernel_pair_le L b K hg i hy hx)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Both single-endpoint flip bounds in the real order on complex entries. -/
theorem tfim_sqrt_gibbsDensity_flip_le (hg : 0 < g) (i : Site L)
    (y x : SpinConfig (Site L)) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    S (flip i y) x ≤ (tfimPairRatioBound K g : ℂ) * S y x ∧
    S y (flip i x) ≤ (tfimPairRatioBound K g : ℂ) * S y x := by
  intro S
  have him (s r) : (S s r).im = 0 := (tfim_sqrt_gibbsDensity_apply_pos L b K hg s r).1
  simp only [Complex.le_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him,
    mul_zero, and_true]
  exact ⟨tfim_sqrt_gibbsDensity_pair_le L b K hg i (fun _ hj => flip_apply_ne hj y)
      (fun _ _ => rfl),
    tfim_sqrt_gibbsDensity_pair_le L b K hg i (fun _ _ => rfl)
      (fun _ hj => flip_apply_ne hj x)⟩

/-- Appendix L, p. 161, L5880. The four joint masses with the other sites
fixed have uniformly bounded ratio. Normalizing them by a common fiber mass
preserves the same bound. -/
theorem tfim_pair_weights_ratio (hg : 0 < g) (i : Site L)
    {y' x' y x : SpinConfig (Site L)}
    (hy : ∀ j, j ≠ i → y' j = y j) (hx : ∀ j, j ≠ i → x' j = x j) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ‖S y' x'‖ ^ 2 ≤ tfimPairRatioBound K g ^ 2 * ‖S y x‖ ^ 2 := by
  intro S
  have hreal (s r) : (S s r).re = ‖S s r‖ := by
    obtain ⟨hi, hr⟩ := tfim_sqrt_gibbsDensity_apply_pos L b K hg s r
    exact Complex.re_eq_norm.mpr (Complex.nonneg_iff.mpr ⟨hr.le, hi.symm⟩)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← hreal, ← hreal]
  exact tfim_sqrt_gibbsDensity_pair_le L b K hg i hy hx

end TFIMCKG
