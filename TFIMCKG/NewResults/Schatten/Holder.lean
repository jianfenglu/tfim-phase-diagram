module

public import TFIMCKG.NewResults.ShortRoot.Defect
public import TFIMCKG.GaussianCutOperatorNorm
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Max

/-! Hölder for a product of m arbitrary matrices at exponent 2m.
In a finite family closed under adjoints, reflect a maximizing word
one letter at a time. Each reflection extends its alternating prefix.
This is the nonnormal estimate needed in L5813–5817. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace Pointwise Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem holder_reflect (A B Z : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n (A * B * Z)‖^2 ≤
      ‖gaussianVectorizeEquiv n (Aᴴ * (A * B))‖ * ‖gaussianVectorizeEquiv n (B * Z * Zᴴ)‖ := by
  let X := Aᴴ * (A * B)
  let Y := B * Z * Zᴴ
  have he : inner ℂ (gaussianVectorizeEquiv n (A * B * Z)) (gaussianVectorizeEquiv n (A * B * Z)) =
      inner ℂ (gaussianVectorizeEquiv n X) (gaussianVectorizeEquiv n Y) := by
    unfold X Y
    rw [gaussianVectorize_inner, gaussianVectorize_inner, gaussianHSPairing, gaussianHSPairing,
      Matrix.conjTranspose_mul, mul_assoc Zᴴ, Matrix.trace_mul_comm Zᴴ]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem holder_extend (A W : Matrix n n ℂ) (k : ℕ)
    (h : A * W * (A * W)ᴴ = (A * Aᴴ) ^ k) :
    Aᴴ * (A * W) * (Aᴴ * (A * W))ᴴ = (Aᴴ * (Aᴴ)ᴴ) ^ (k+1) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_assoc Aᴴ, ← mul_assoc (A*W), h, ← mul_assoc Aᴴ, ← mul_pow_mul Aᴴ,
    mul_assoc, ← pow_succ]

private theorem holder_maximum {m : ℕ} (hm : 0 < m) (S : Finset (Matrix n n ℂ))
    (hs : ∀ A ∈ S, Aᴴ ∈ S) (hu : ∀ A ∈ S, schattenEven m A ≤ 1)
    (M : ℝ) (hp : 0 < M) (hM : ∀ D ∈ S^m, ‖gaussianVectorizeEquiv n D‖ ≤ M)
    (l k : ℕ) (hkl : k+1+l = m) (A W R : Matrix n n ℂ)
    (ha : A ∈ S) (hw : W ∈ S^k) (hr : R ∈ S^l)
    (he : A * W * (A * W)ᴴ = (A * Aᴴ)^(k+1))
    (hmax : ‖gaussianVectorizeEquiv n (A * W * R)‖ = M) : M ≤ 1 := by
  induction l generalizing k A W R with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hr
    rw [hr, mul_one] at hmax
    rw [Nat.add_zero] at hkl
    have hb := schattenEven_moment_le hm A (hu A ha)
    have hval : M^2 = ((Aᴴ*A)^m).trace.re := by
      rw [← hmax, norm_sq_eq_re_inner (𝕜 := ℂ), gaussianVectorize_inner, gaussianHSPairing,
        Matrix.trace_mul_comm, he, hkl]
      exact schattenEven_moment_flip A m
    rw [one_pow] at hb
    nlinarith only [hval, hb]
  | succ l ih =>
    rw [pow_succ] at hr
    obtain ⟨R,hr',Z,hz,rfl⟩ := Finset.mem_mul.mp hr
    let B := W*R
    have hb : B ∈ S^(k+l) := by rw [pow_add]; exact Finset.mul_mem_mul hw hr'
    have hy : B * Z * Zᴴ ∈ S^m := by
      rw [show m = (k+l+1)+1 by omega, pow_succ, pow_succ]
      exact Finset.mul_mem_mul (Finset.mul_mem_mul hb hz) (hs Z hz)
    have hw' : A*W ∈ S^(k+1) := by rw [pow_succ']; exact Finset.mul_mem_mul ha hw
    have hx : Aᴴ * (A * B) ∈ S^m := by
      rw [show m = (k+l+1)+1 by omega, pow_succ', pow_succ']
      exact Finset.mul_mem_mul (hs A ha) (Finset.mul_mem_mul ha hb)
    have heq : A * B * Z = A * W * (R * Z) := by unfold B; simp only [mul_assoc]
    have h := holder_reflect A B Z
    rw [heq, hmax, sq] at h
    have hx' := h.trans (mul_le_mul_of_nonneg_left (hM _ hy) (norm_nonneg _))
    have hx'' := le_antisymm (hM _ hx) (le_of_mul_le_mul_right hx' hp)
    refine ih (k+1) (by omega) Aᴴ (A*W) R (hs A ha) hw' hr' (holder_extend A W _ he) ?_
    simpa only [B, mul_assoc] using hx''

private theorem holder_unit {m : ℕ} (hm : 0 < m) (S : Finset (Matrix n n ℂ))
    (hs : ∀ A ∈ S, Aᴴ ∈ S) (hu : ∀ A ∈ S, schattenEven m A ≤ 1)
    (D : Matrix n n ℂ) (hD : D ∈ S^m) : ‖gaussianVectorizeEquiv n D‖ ≤ 1 := by
  let f := fun X => ‖gaussianVectorizeEquiv n X‖
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image (S^m) f ⟨D,hD⟩
  refine (hmax _ hD).trans ?_
  by_cases hp : 0 < f P
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ'] at hP
    obtain ⟨A,hA,R,hR,rfl⟩ := Finset.mem_mul.mp hP
    refine holder_maximum hm S hs hu _ hp hmax l 0 (by omega) A 1 R hA
      (by simp) hR (by simp) ?_
    rw [mul_one]
  · exact (le_of_not_gt hp).trans zero_le_one

theorem schattenEven_unit_list (X : List (Matrix n n ℂ)) (hx : 0 < X.length)
    (h : ∀ A ∈ X, schattenEven X.length A ≤ 1) :
    ‖gaussianVectorizeEquiv n X.prod‖ ≤ 1 := by
  let S := X.toFinset ∪ X.toFinset.image Matrix.conjTranspose
  have hs (A : Matrix n n ℂ) : A ∈ S ↔ A ∈ X ∨ Aᴴ ∈ X := by
    simp only [S, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    exact or_congr Iff.rfl ⟨fun ⟨a, ha, he⟩ => by rw [← he, Matrix.conjTranspose_conjTranspose]; exact ha,
      fun ha => ⟨_,ha,Matrix.conjTranspose_conjTranspose _⟩⟩
  have ha : ∀ A ∈ S, Aᴴ ∈ S := by
    intro A hA
    rw [hs, Matrix.conjTranspose_conjTranspose, or_comm]
    exact (hs A).mp hA
  have hu : ∀ A ∈ S, schattenEven X.length A ≤ 1 := by
    intro A hA
    rcases (hs A).mp hA with h'|h'
    · exact h A h'
    · rw [← schattenEven_conjTranspose]
      exact h _ h'
  apply holder_unit hx S ha hu
  rw [Finset.mem_pow]
  refine ⟨fun i => ⟨X.get i, (hs _).mpr (Or.inl (List.get_mem _ _))⟩, ?_⟩
  simp

theorem schattenEven_zero_iff {m : ℕ} (hm : 0 < m) (A : Matrix n n ℂ) :
    schattenEven m A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hA := Matrix.posSemidef_conjTranspose_mul_self A
    have h' := (schattenEven_pow hm A).symm
    rw [h, zero_pow (by positivity : 2*m ≠ 0), disorderedTracePower_spectrum _ hA.isHermitian,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) m)] at h'
    rw [← Matrix.conjTranspose_mul_self_eq_zero, ← hA.isHermitian.eigenvalues_eq_zero_iff]
    exact funext fun i => eq_zero_of_pow_eq_zero (h' i (Finset.mem_univ _))
  · rintro rfl
    simp [schattenEven, zero_pow hm.ne']
    exact Real.zero_rpow (by positivity)

private theorem holder_scale {m : ℕ} (hm : 0 < m) (X : List (Matrix n n ℂ)) :
    ∃ Y : List (Matrix n n ℂ), Y.length = X.length ∧
      (∀ A ∈ Y, schattenEven m A ≤ 1) ∧
      X.prod = (X.map (schattenEven m)).prod • Y.prod := by
  induction X with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons A X ih =>
    obtain ⟨Y, hy, hu, he⟩ := ih
    let c := schattenEven m A
    let B := c⁻¹ • A
    have hb : schattenEven m B ≤ 1 := by
      unfold B
      rw [← Complex.coe_smul, schattenEven_smul hm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (schattenEven_nonneg _ _))]
      exact inv_mul_le_one
    have ha : c • B = A := by
      by_cases hc : c = 0
      · rw [hc, zero_smul]
        exact ((schattenEven_zero_iff hm _).mp hc).symm
      exact smul_inv_smul₀ hc A
    refine ⟨B::Y, by simp [hy], ?_, ?_⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact hb
      · exact hu _ h
    · rw [List.prod_cons, List.map_cons, List.prod_cons, List.prod_cons, he, mul_smul,
        ← Matrix.mul_smul, ← Matrix.smul_mul, ha]

/-- Equal-exponent Schatten Hölder. The factors can be singular and
nonnormal. There is no prefactor depending on the matrix dimension. -/
theorem schattenEven_holder_list {m : ℕ} (hm : 0 < m)
    (X : List (Matrix n n ℂ)) (hlen : X.length = m) :
    ‖gaussianVectorizeEquiv n X.prod‖ ≤ (X.map (schattenEven m)).prod := by
  obtain ⟨Y, hy, hu, he⟩ := holder_scale hm X
  have hp : 0 ≤ (X.map (schattenEven m)).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hx
    exact schattenEven_nonneg _ _
  have hl := hy.trans hlen
  have h := schattenEven_unit_list Y (by omega) (by rwa [hl])
  rw [he, ← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_right hp h

end TFIMCKG
