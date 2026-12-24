module
public import TFIMCKG.TransportHeatMatrix

/-! The exact heat filter on Euclidean matrix vectors, including its
energy cap and squared loss. This supplies the quadratic hypotheses
of the abstract ordered-suffix lemma. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

def transportHeatAction (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (A *ᵥ (WithLp.ofLp v))

def transportHeatEnergy (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) : ℝ :=
  (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ (WithLp.ofLp v))).re

omit [DecidableEq n] in
theorem transportHeatEnergy_sub (A B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    transportHeatEnergy (A-B) v = transportHeatEnergy A v - transportHeatEnergy B v := by
  simp [transportHeatEnergy, Matrix.sub_mulVec, dotProduct_sub]

omit [DecidableEq n] in
theorem transportHeatEnergy_smul_real (c : ℝ) (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    transportHeatEnergy ((c:ℂ) • A) v = c * transportHeatEnergy A v := by
  simp [transportHeatEnergy, Matrix.smul_mulVec, dotProduct_smul]

theorem transportHeatEnergy_one (v : EuclideanSpace ℂ n) :
    transportHeatEnergy (1 : Matrix n n ℂ) v = ‖v‖^2 := by
  rw [transportHeatEnergy,Matrix.one_mulVec,dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  norm_num [pow_two,Complex.mul_re,RCLike.ofReal_re,RCLike.ofReal_im]

omit [DecidableEq n] in
theorem transportHeatEnergy_congr (A B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    transportHeatEnergy A (transportHeatAction B v) =
      transportHeatEnergy (Bᴴ * A * B) v := by
  simp only [transportHeatEnergy,transportHeatAction,WithLp.ofLp_toLp,
    Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

omit [DecidableEq n] in
theorem transportHeatEnergy_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℂ n) : 0 ≤ transportHeatEnergy A v :=
  hA.re_dotProduct_nonneg (WithLp.ofLp v)

omit [DecidableEq n] in
theorem transportHeatAction_sub (A B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    transportHeatAction (A-B) v = transportHeatAction A v - transportHeatAction B v := by
  apply (WithLp.ofLp_injective 2)
  simp [transportHeatAction,Matrix.sub_mulVec]

theorem transportHeatAction_one (v : EuclideanSpace ℂ n) :
    transportHeatAction (1 : Matrix n n ℂ) v = v := by
  simp [transportHeatAction]

omit [DecidableEq n] in
theorem transportHeatEnergy_monotone (A B : Matrix n n ℂ) (hAB : (B-A).PosSemidef)
    (v : EuclideanSpace ℂ n) : transportHeatEnergy A v ≤ transportHeatEnergy B v := by
  have h := transportHeatEnergy_nonneg hAB v
  rwa [transportHeatEnergy_sub,sub_nonneg] at h

theorem transportHeatAction_loss {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) (v : EuclideanSpace ℂ n) :
    ‖v - transportHeatAction (purificationHeatP G t) v‖^2 ≤
      t*transportHeatEnergy G v := by
  have h := transportHeatEnergy_nonneg (purificationHeat_small_matrix hG t ht) v
  rw [transportHeatEnergy_sub,transportHeatEnergy_smul_real,sub_nonneg] at h
  have hEq : ‖v - transportHeatAction (purificationHeatP G t) v‖^2 =
      transportHeatEnergy ((1-purificationHeatP G t)^2) v := by
    have ha : transportHeatAction (1-purificationHeatP G t) v =
        v - transportHeatAction (purificationHeatP G t) v := by
      rw [transportHeatAction_sub,transportHeatAction_one]
    rw [←ha,←transportHeatEnergy_one,
      transportHeatEnergy_congr, Matrix.mul_one,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      purificationHeatP_star hG.isHermitian,pow_two]
  rwa [hEq]

theorem transportHeatAction_cap {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 < t) (v : EuclideanSpace ℂ n) :
    transportHeatEnergy G (transportHeatAction (purificationHeatP G t) v) ≤
      ‖v‖^2/(2*Real.exp 1*t) := by
  have h := transportHeatEnergy_nonneg (purificationHeat_large_matrix hG t ht) v
  rw [transportHeatEnergy_sub,transportHeatEnergy_smul_real,transportHeatEnergy_one,
    sub_nonneg] at h
  rw [transportHeatEnergy_congr,purificationHeatP_star hG.isHermitian]
  calc
    _ ≤ (1/(2*Real.exp 1*t))*‖v‖^2 := h
    _ = _ := by ring

theorem transportHeatAction_energy_nonincrease {G : Matrix n n ℂ} (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) (v : EuclideanSpace ℂ n) :
    transportHeatEnergy G (transportHeatAction (purificationHeatP G t) v) ≤
      transportHeatEnergy G v := by
  have h := transportHeatEnergy_nonneg (purificationHeatP_energy_nonincrease hG t ht) v
  rw [transportHeatEnergy_sub,sub_nonneg] at h
  rw [transportHeatEnergy_congr,purificationHeatP_star hG.isHermitian]
  exact h

/-- Suffix estimate for the actual matrix heat filters of any monotonically
nested family of positive parent matrices. -/
theorem transportHeatMatrix_ordered_suffix_bound (G : ℕ → Matrix n n ℂ)
    (hG : ∀ j, (G j).PosSemidef)
    (hmono : ∀ {k l}, k ≤ l → (G l - G k).PosSemidef)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (k j : ℕ) (hkj : k < j) (z : EuclideanSpace ℂ n) :
    let P a := transportHeatAction (purificationHeatP (G a) (t a))
    let w := (List.range' (k+1) (j-(k+1))).foldr (fun i y => P i y) (P j z)
    ‖w-P k w‖ ≤ Real.sqrt (t k/(2*Real.exp 1*t j))*‖z‖ :=
  purificationHeat_ordered_suffix_bound _ (fun l => transportHeatEnergy (G l)) t ht
    (fun hk => transportHeatEnergy_monotone _ _ (hmono hk))
    (fun l => transportHeatAction_energy_nonincrease (hG l) _ (ht l).le)
    (fun l => transportHeatAction_loss (hG l) _ (ht l).le)
    (fun l => transportHeatAction_cap (hG l) _ (ht l)) k j hkj z

end TFIMCKG
