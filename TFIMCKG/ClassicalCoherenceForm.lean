module
public import TFIMCKG.ClassicalDiagonalDynamics
public import TFIMCKG.GaussianSpectralSign

/-! The actual Z proposals penalize every off-diagonal matrix coefficient.
The other proposals are discarded only after passing to the positive Gibbs
carré du champ; no pointwise sign of a KMS coherence coefficient is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.Operator

theorem classical_z_mismatch {L : ℕ} (s t : SpinConfig (Site L)) (hne : s ≠ t) :
    4 ≤ ∑ x : Site L, (spin (s x) - spin (t x))^2 := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! h; exact hne (funext h)
  have hii : (spin (s i)-spin (t i))^2 = 4 := by
    cases hs : s i <;> cases ht : t i <;> simp_all [spin] <;> norm_num
  rw [←hii]
  exact Finset.single_le_sum (fun (j : Site L) _ => sq_nonneg (spin (s j)-spin (t j)))
    (Finset.mem_univ i)

theorem classicalZ_commutator_coverage {L : ℕ}
    (B : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hz : ∀ s, B s s = 0) :
    4 * gaussianHSNormSq B ≤ ∑ x : Site L, gaussianHSNormSq (pauliZ x * B - B * pauliZ x) := by
  let w (x : Site L) (s t : SpinConfig (Site L)) := (spin (s x)-spin (t x))^2
  have he (x : Site L) : pauliZ x = Matrix.diagonal (fun s => (spin (s x):ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [pauliZ,h]
  have hz' (x : Site L) (s t : SpinConfig (Site L)) :
      ‖(pauliZ x * B-B*pauliZ x) s t‖^2 = w x s t * ‖B s t‖^2 := by
    rw [he,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      mul_comm (B s t),←sub_mul,←Complex.ofReal_sub,norm_mul,mul_pow,
      Complex.norm_real, Real.norm_eq_abs,sq_abs]
  simp only [gaussianHSNormSq,Finset.mul_sum,hz']
  rw [Finset.sum_comm (f := fun x s => ∑ t, w x s t * ‖B s t‖^2)]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.sum_comm (f := fun x t => w x s t * ‖B s t‖^2)]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : s = t
  · subst t; simp [hz]
  · rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (classical_z_mismatch s t h) (sq_nonneg _)

theorem classical_z_jump {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L) (z : ℝ) :
    gaussianJump (hamiltonian L b K 0) (pauliZ x) z =
      (gaussianBohrCoefficient 0 z : ℂ) • pauliZ x := by
  ext i j
  rw [gaussianJump_diagonal_entry (hamiltonian_isHermitian L b K 0) _ (zeroField_hamiltonian_eq_diagonal L b K), Matrix.smul_apply]
  by_cases h : i=j <;> simp [pauliZ,h,gaussianBohrCoefficient,smul_eq_mul]
  
private theorem classical_HS_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℂ) :
    gaussianHSNormSq ((c:ℂ) • A) = c^2*gaussianHSNormSq A := by
  simp [gaussianHSNormSq,Matrix.smul_apply,mul_pow,Finset.mul_sum,
    Complex.norm_real, Real.norm_eq_abs,sq_abs]

theorem classical_z_energy (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L)
    (A R : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hR : R*pauliZ x = pauliZ x*R) :
    ∫ z, gaussianCommutatorDensity (hamiltonian L b K 0) (pauliZ x) A R z =
    classicalSingleFlipRate 0 * gaussianHSNormSq (pauliZ x * (A*R) - (A*R)*pauliZ x) := by
  have h (z : ℝ) :
      gaussianCommutatorDensity (hamiltonian L b K 0) (pauliZ x) A R z =
      (gaussianWeight z * gaussianBohrCoefficient 0 z * gaussianBohrCoefficient 0 z) *
      gaussianHSNormSq (pauliZ x*(A*R)-(A*R)*pauliZ x) := by
    rw [gaussianCommutatorDensity,classical_z_jump,Matrix.smul_mul,Matrix.mul_smul,
      ←smul_sub,Matrix.smul_mul,classical_HS_smul,sub_mul]
    have hi : (pauliZ x*A)*R - (A*pauliZ x)*R = pauliZ x*(A*R)-(A*R)*pauliZ x := by
      simp only [mul_assoc,hR]
    rw [hi]
    ring
  simp_rw [h,integral_mul_const]
  rfl

private theorem classical_z_sum_select {V : Type*} [Fintype V] (G : V × Fin 3 → ℝ)
    (hG : ∀a,0 ≤ G a) : ∑ x : V, G (x,2) ≤ ∑ a, G a := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
    (f := fun a : Fin 3 => G (x,a)) (fun a _ => hG (x,a)) (Finset.mem_univ (2:Fin 3))

theorem classical_zero_diag_carre_lower (L : ℕ) (b : Boundary) (K : ℝ)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hz : ∀s, A s s=0) :
    4 * classicalSingleFlipRate 0 *
      gaussianHSNormSq (A * gibbsSqrt _ (hamiltonian_isHermitian L b K 0)) ≤
      gaussianCommutatorEnergy (hamiltonian L b K 0) (pauliProposals L) A
        (gibbsSqrt _ (hamiltonian_isHermitian L b K 0)) := by
  let R := gibbsSqrt _ (hamiltonian_isHermitian L b K 0)
  have hd : ∀ s, (A*R) s s=0 := by
    intro s
    simp [R,classical_gibbsSqrt_diag,Matrix.mul_diagonal,hz]
  have hcomm (x : Site L) : R*pauliZ x=pauliZ x*R := by
    have h : pauliZ x = Matrix.diagonal (fun s => (spin (s x):ℂ)) := by
      ext i j; by_cases h : i=j <;> simp [pauliZ,h]
    rw [h]
    simp only [R,classical_gibbsSqrt_diag,Matrix.diagonal_mul_diagonal]
    congr 1; funext; exact mul_comm _ _
  have hsum := classicalZ_commutator_coverage (A*R) hd
  calc
    _ = classicalSingleFlipRate 0 * (4 * gaussianHSNormSq (A*R)) := by ring
    _ ≤ classicalSingleFlipRate 0 * ∑x, gaussianHSNormSq (pauliZ x*(A*R)-(A*R)*pauliZ x) :=
      mul_le_mul_of_nonneg_left hsum (classicalSingleFlipRate_pos 0).le
    _ ≤ _ := by
      let G (j : Site L × Fin 3) : ℝ := ∫ z, gaussianCommutatorDensity
        (hamiltonian L b K 0) (pauliProposals L j) A R z
      have hn (j : Site L × Fin 3) : 0 ≤ G j :=
        integral_nonneg (gaussianCommutatorDensity_nonneg _ _ _ _)
      have he (x : Site L) : G (x,2) = classicalSingleFlipRate 0 *
          gaussianHSNormSq (pauliZ x*(A*R)-(A*R)*pauliZ x) := by
        dsimp only [G,pauliProposals_two]
        exact classical_z_energy L b K x A R (hcomm x)
      change _ ≤ ∑a, G a
      rw [Finset.mul_sum]
      calc
        _ = ∑ x : Site L, G (x,2) := Finset.sum_congr rfl (fun x _ => (he x).symm)
        _ ≤ _ := classical_z_sum_select G hn

end TFIMCKG

