module

public import TFIMCKG.RegionalSemigroupCP

/-! Quantitative commutant localization of full Kraus columns. Finite-group
twirling keeps one collective error bound, independent of the Kraus count. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {n ι G : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Stack a family of operators into one rectangular column. The norm on
this matrix is its Hilbert-space operator norm, not an entrywise supremum. -/
def regionalKrausColumn (Γ : ι → Matrix n n ℂ) : Matrix (ι × n) n ℂ :=
  Matrix.of fun r j => Γ r.1 r.2 j

omit [DecidableEq n] in
private theorem regCol_gram (Γ : ι → Matrix n n ℂ) :
    (regionalKrausColumn Γ)ᴴ * regionalKrausColumn Γ = ∑ a, (Γ a)ᴴ * Γ a := by
  ext i j
  simp [regionalKrausColumn, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]

/-- Turning the channel's error in fixing a remote unitary into a whole-column
bound costs a square root but has no factor counting Kraus operators. -/
theorem regionalKrausColumn_conjugation_bound
    (Γ : ι → Matrix n n ℂ) (h : (∑ a, (Γ a)ᴴ * Γ a) = 1)
    (U : ↥(unitary (Matrix n n ℂ))) :
    let u : Matrix n n ℂ := U
    ‖regionalKrausColumn (fun a => Γ a - uᴴ * Γ a * u)‖ ^ 2 ≤
      2 * ‖u - entropyKrausChannel Γ u‖ := by
  let u : Matrix n n ℂ := U
  let D := u - entropyKrausChannel Γ u
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have huv : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have eq (A : Matrix n n ℂ) : A - uᴴ*A*u = uᴴ*(u*A - A*u) := by
    rw [mul_sub, ← mul_assoc, hu, one_mul, mul_assoc]
  have hg (A : Matrix n n ℂ) :
      (A-uᴴ*A*u)ᴴ * (A-uᴴ*A*u) = (A*u-u*A)ᴴ * (A*u-u*A) := by
    rw [eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc, ← mul_assoc u uᴴ,
      huv, one_mul]
    rw [← neg_sub (A*u) (u*A), Matrix.conjTranspose_neg, neg_mul_neg]
  have hGram : (regionalKrausColumn (fun a => Γ a-uᴴ*Γ a*u))ᴴ *
      regionalKrausColumn (fun a => Γ a-uᴴ*Γ a*u) = uᴴ*D+Dᴴ*u := by
    rw [regCol_gram]
    simp only [hg]
    apply (entropyKraus_sum_remote_commutator Γ h U).trans
    dsimp only [D, u] at *
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, hu]
    rw [show (2 : Matrix n n ℂ) = 1 + 1 by norm_num]
    abel
  have hleft : ‖uᴴ*D‖ = ‖D‖ := CStarRing.norm_coe_unitary_mul (star U) D
  have hright : ‖Dᴴ*u‖ = ‖D‖ :=
    (CStarRing.norm_mul_coe_unitary Dᴴ U).trans (Matrix.l2_opNorm_conjTranspose D)
  change ‖regionalKrausColumn (fun a => Γ a-uᴴ*Γ a*u)‖^2 ≤ 2*‖D‖
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hGram, two_mul]
  exact (norm_add_le _ _).trans_eq (congrArg₂ (·+·) hleft hright)


variable [Group G] [Fintype G]

/-- Finite outside-unitary twirl. For a group spanning the outside algebra
the result lies in its commutant, without choosing individual Kraus gauges. -/
def regionalKrausTwirl (U : G →* ↥(unitary (Matrix n n ℂ))) (A : Matrix n n ℂ) :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (U g : Matrix n n ℂ)ᴴ * A * U g

theorem regionalKrausTwirl_commute (U : G →* ↥(unitary (Matrix n n ℂ)))
    (A : Matrix n n ℂ) (h : G) : Commute (regionalKrausTwirl U A) (U h : Matrix n n ℂ) := by
  let T (g : G) := (U g : Matrix n n ℂ)ᴴ * A * U g
  let u : Matrix n n ℂ := U h
  have hu : u * uᴴ = 1 := Unitary.coe_mul_star_self (U h)
  have hg (g : G) : uᴴ * T g * u = T (g*h) := by
    simp [u, T, map_mul, Matrix.conjTranspose_mul, mul_assoc]
  have hsum : ∑ g : G, T (g*h) = ∑ g : G, T g :=
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  have he : uᴴ * regionalKrausTwirl U A * u = regionalKrausTwirl U A := by
    change uᴴ * ((Fintype.card G : ℝ)⁻¹ • ∑ g, T g) * u = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hg]
    rw [hsum]; rfl
  have HH := congrArg (fun B : Matrix n n ℂ => u*B) he
  change regionalKrausTwirl U A * u = u * regionalKrausTwirl U A
  simpa only [← mul_assoc, hu, one_mul] using HH

/-- Quantitative simultaneous localization: if a unital Kraus channel fixes
each remote group unitary to accuracy ε, a column of exactly commuting
approximants lies within √(2ε), in rectangular operator norm. -/
theorem regionalKrausTwirl_column_bound
    (Γ : ι → Matrix n n ℂ) (h : (∑ a, (Γ a)ᴴ * Γ a) = 1)
    (U : G →* ↥(unitary (Matrix n n ℂ))) (ε : ℝ)
    (hε : ∀ g, ‖(U g : Matrix n n ℂ) - entropyKrausChannel Γ (U g)‖ ≤ ε) :
    ‖regionalKrausColumn (fun a => Γ a - regionalKrausTwirl U (Γ a))‖ ≤ Real.sqrt (2*ε) := by
  let X (g : G) := regionalKrausColumn
    (fun a => Γ a - (U g : Matrix n n ℂ)ᴴ * Γ a * (U g : Matrix n n ℂ))
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx (g : G) : ‖X g‖ ≤ Real.sqrt (2*ε) :=
    Real.le_sqrt_of_sq_le ((regionalKrausColumn_conjugation_bound Γ h (U g)).trans
      (mul_le_mul_of_nonneg_left (hε g) (by norm_num)))
  have he : regionalKrausColumn (fun a => Γ a - regionalKrausTwirl U (Γ a)) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g, X g := by
    ext ⟨a,i⟩ j
    simp only [regionalKrausColumn, regionalKrausTwirl, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.sum_apply, X, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g, ‖X g‖ := by gcongr; apply norm_sum_le
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _ : G, Real.sqrt (2*ε) := by
      gcongr with g; exact hx g
    _ = _ := by simp [← mul_assoc, hn]

open scoped CStarAlgebra ComplexOrder MatrixOrder

/-- A finite-region implementation of the Kraus-localization step, stated
directly for the actual physical CKG channel. The remote-unitary error
is the locality input; no separate Kraus representation is assumed. -/
theorem gaussianRegionalSemigroup_remote_column_bound [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (U : G →* ↥(unitary (Matrix n n ℂ))) (ε : ℝ)
    (he : ∀ g, ‖(U g : Matrix n n ℂ) - gaussianRegionalSemigroupCP hQ p hp t ht (U g)‖ ≤ ε) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    ∃ B : n × n → Matrix n n ℂ,
      (∀ a g, Commute (B a) (U g : Matrix n n ℂ)) ∧
      ‖regionalKrausColumn (fun a => Γ a - B a)‖ ≤ Real.sqrt (2*ε) := by
  let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  have hΓ := entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)
  refine ⟨fun a => regionalKrausTwirl U (Γ a), fun a g => regionalKrausTwirl_commute U _ _, ?_⟩
  apply regionalKrausTwirl_column_bound Γ hΓ.2
  intro g
  rw [← hΓ.1]
  exact he g

end TFIMCKG
