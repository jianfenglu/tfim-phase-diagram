module
public import TFIMCKG.ExteriorVariationalBudget

/-! Scalar error separation for the faithful-state variational estimate.
The additive accuracy is paid by the explicit time and regularization
errors, with the energy-dependent term retained separately. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem exterior_variational_accuracy_separation {D R P t a c B E N δ η : ℝ}
    (hP : 0≤P) (hc : 0≤c) (ht : 0<t) (hE : 0≤E) (hN : 0≤N) (hδ : 0≤δ)
    (hD : D≤R+P*((a+c*Real.sqrt (2*E+4*δ*N))/t+t*B))
    (hη : R+P*(a/t+t*B+(c/t)*Real.sqrt (4*δ*N))≤η) :
    D≤η+(P*c*Real.sqrt 2/t)*Real.sqrt E := by
  have hA : 0≤2*E := by positivity
  have hB : 0≤4*δ*N := by positivity
  have hsum : Real.sqrt (2*E+4*δ*N)≤Real.sqrt (2*E)+Real.sqrt (4*δ*N) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (add_nonneg hA hB),add_sq,Real.sq_sqrt hA,Real.sq_sqrt hB]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg (2*E)) (Real.sqrt_nonneg (4*δ*N))]
  have hm : 0≤P*c/t := by positivity
  have h := mul_le_mul_of_nonneg_left hsum hm
  rw [Real.sqrt_mul (show (0:ℝ)≤2 by norm_num)] at h
  calc
    _≤R+P*(a/t+t*B)+(P*c/t)*Real.sqrt (2*E+4*δ*N) := by
      apply hD.trans_eq
      ring
    _≤R+P*(a/t+t*B)+(P*c/t)*(Real.sqrt 2*Real.sqrt E+Real.sqrt (4*δ*N)) := add_le_add_right h _
    _=(R+P*(a/t+t*B+(c/t)*Real.sqrt (4*δ*N)))+(P*c*Real.sqrt 2/t)*Real.sqrt E := by ring
    _≤_ := add_le_add_left hη _

end TFIMCKG
