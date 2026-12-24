module
public import TFIMCKG.TransportHeatScalars
public import TFIMCKG.GaussianBohr
public import Mathlib.Analysis.Matrix.PosDef

/-! The single-filter quadratic estimates for actual positive
matrices, applied before any nested regional comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

def purificationHeatP (G : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((-t : ℝ) : ℂ) • G)

private def purificationHeatDiag {G : Matrix n n ℂ} (hG : G.IsHermitian) :
    (n → ℂ) →ₐ[ℂ] Matrix n n ℂ :=
  (Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := n) (α := ℂ) ℂ)

private theorem purificationHeatDiag_apply {G : Matrix n n ℂ} (hG : G.IsHermitian) (f : n→ℂ) :
    purificationHeatDiag hG f =
      (hG.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal f *
        (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [purificationHeatDiag]
  change Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary (Matrix.diagonal f) = _
  rw [Unitary.conjStarAlgAut_apply]
  rfl

private theorem purificationHeatDiag_pos {G : Matrix n n ℂ} (hG : G.IsHermitian)
    (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (purificationHeatDiag hG (fun i => (f i : ℂ))).PosSemidef := by
  have hu := Unitary.isUnit_coe (U := hG.eigenvectorUnitary)
  rw [purificationHeatDiag_apply,←Matrix.star_eq_conjTranspose,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu, Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hf i

private theorem purificationHeatP_diag {G : Matrix n n ℂ} (hG : G.IsHermitian) (t : ℝ) :
    purificationHeatP G t =
      purificationHeatDiag hG (fun i => (Real.exp (-t*hG.eigenvalues i) : ℝ)) := by
  rw [purificationHeatP,exp_smul_spectral hG,purificationHeatDiag_apply]
  have he : (fun i => Complex.exp ((↑(-t) : ℂ) * (hG.eigenvalues i : ℂ))) =
      (fun i => (Real.exp (-t*hG.eigenvalues i) : ℂ)) := by
    funext i
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [he]

private theorem purificationHeatG_diag {G : Matrix n n ℂ} (hG : G.IsHermitian) :
    G = purificationHeatDiag hG (fun i => (hG.eigenvalues i : ℂ)) := by
  rw [purificationHeatDiag_apply]
  exact hG.spectral_theorem

theorem purificationHeat_small_matrix {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    ((((t : ℂ) • G) - (1 - purificationHeatP G t)^2)).PosSemidef := by
  let h := hG.isHermitian
  let f : n → ℝ := fun i => t*h.eigenvalues i - (1-Real.exp (-t*h.eigenvalues i))^2
  have hpos : ∀ i, 0 ≤ f i := by
    intro i
    refine sub_nonneg.mpr ?_
    simpa only [neg_mul] using purificationHeat_loss_sq_le (t*h.eigenvalues i)
      (mul_nonneg ht (hG.eigenvalues_nonneg i))
  have hEq : (t:ℂ) • G - (1 - purificationHeatP G t)^2 =
      purificationHeatDiag h (fun i => (f i : ℂ)) := by
    nth_rw 1 [purificationHeatG_diag h]
    rw [purificationHeatP_diag h,←map_smul,←map_one (purificationHeatDiag h),
      ←map_sub,←map_pow,←map_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,f]
    push_cast
    rfl
  rw [hEq]
  exact purificationHeatDiag_pos h f hpos

theorem purificationHeat_large_matrix {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 < t) :
    (((1/(2*Real.exp 1*t) : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      purificationHeatP G t * G * purificationHeatP G t).PosSemidef := by
  let h := hG.isHermitian
  let f : n → ℝ := fun i => 1/(2*Real.exp 1*t) -
    Real.exp (-t*h.eigenvalues i) * h.eigenvalues i * Real.exp (-t*h.eigenvalues i)
  have hpos : ∀ i, 0 ≤ f i := by
    intro i
    have he : Real.exp (-t*h.eigenvalues i) * h.eigenvalues i * Real.exp (-t*h.eigenvalues i) =
        h.eigenvalues i * Real.exp (-2*t*h.eigenvalues i) := by
      rw [mul_comm (Real.exp _) (h.eigenvalues i),mul_assoc,←Real.exp_add]
      congr 2
      ring
    exact sub_nonneg.mpr (he.le.trans (purificationHeat_energy_cap _ t ht))
  have hEq : ((1/(2*Real.exp 1*t) : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      purificationHeatP G t * G * purificationHeatP G t =
      purificationHeatDiag h (fun i => (f i : ℂ)) := by
    rw [purificationHeatP_diag h]
    conv_lhs => enter [2,1,2]; rw [purificationHeatG_diag h]
    rw [←map_one (purificationHeatDiag h),←map_smul,←map_mul,←map_mul,←map_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,f]
    push_cast
    ring
  rw [hEq]
  exact purificationHeatDiag_pos h f hpos

theorem purificationHeatP_pos {G : Matrix n n ℂ} (hG : G.IsHermitian) (t : ℝ) :
    (purificationHeatP G t).PosSemidef := by
  rw [purificationHeatP_diag hG]
  exact purificationHeatDiag_pos hG _ (fun _ => (Real.exp_pos _).le)

theorem purificationHeatP_star {G : Matrix n n ℂ} (hG : G.IsHermitian) (t : ℝ) :
    (purificationHeatP G t)ᴴ = purificationHeatP G t :=
  (purificationHeatP_pos hG t).isHermitian.eq

theorem purificationHeatP_energy_nonincrease {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (G - purificationHeatP G t * G * purificationHeatP G t).PosSemidef := by
  let h := hG.isHermitian
  let f : n → ℝ := fun i => h.eigenvalues i -
    Real.exp (-t*h.eigenvalues i) * h.eigenvalues i * Real.exp (-t*h.eigenvalues i)
  have hpos : ∀ i, 0 ≤ f i := by
    intro i
    have hi := hG.eigenvalues_nonneg i
    have he : Real.exp (-t*h.eigenvalues i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hi)
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity) he).trans
      (mul_le_of_le_one_left hi he))
  have hEq : G - purificationHeatP G t * G * purificationHeatP G t =
      purificationHeatDiag h (fun i => (f i : ℂ)) := by
    rw [purificationHeatP_diag h]
    nth_rw 1 [purificationHeatG_diag h]
    conv_lhs => enter [2,1,2]; rw [purificationHeatG_diag h]
    rw [←map_mul,←map_mul,←map_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply,Pi.mul_apply,f]
    push_cast
    ring
  rw [hEq]
  exact purificationHeatDiag_pos h f hpos

theorem purificationHeatP_fix_null {G : Matrix n n ℂ} (t : ℝ) (z : n → ℂ)
    (hz : G *ᵥ z = 0) :
    purificationHeatP G t *ᵥ z = z := by
  rw [purificationHeatP]
  have hQ : ((↑(-t) : ℂ) • G) *ᵥ z = 0 := by rw [Matrix.smul_mulVec,hz,smul_zero]
  have hx : ∀ j : ℕ, 0 < j → (((↑(-t) : ℂ) • G)^j) *ᵥ z = 0 := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ,← Matrix.mulVec_mulVec,hQ,Matrix.mulVec_zero]
  -- Use absolute convergence of the matrix exponential with the
  -- continuous action of a fixed vector.
  let M : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun A => A *ᵥ z
      map_add' := fun _ _ => Matrix.add_mulVec _ _ _
      map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
  let hc := M.toContinuousLinearMap
  rw [NormedSpace.exp_eq_tsum ℂ]
  change hc (∑' j : ℕ, _) = z
  rw [ContinuousLinearMap.map_tsum]
  rw [tsum_eq_single 0]
  · simp [hc, M, Matrix.one_mulVec]
  · intro j hj
    change ((j.factorial : ℂ)⁻¹ • (((↑(-t) : ℂ) • G)^j)) *ᵥ z = 0
    rw [Matrix.smul_mulVec,hx j (by omega),smul_zero]
  · exact NormedSpace.expSeries_summable' _

end TFIMCKG
