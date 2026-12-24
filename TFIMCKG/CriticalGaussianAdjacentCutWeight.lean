module
public import TFIMCKG.CriticalGaussianJumpCutIntegratedWeight

/-! Transfer the actual full-to-cut Gaussian weighted bounds to the
adjacent-cut shell weights used by the signed dissipative telescope. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem criticalWeightedNorm_triangle {E : Type*} [NormedAddCommGroup E] (A B G : E) :
    (‖A‖+‖B‖)*‖A-B‖≤2*((‖A‖+‖G‖)*‖A-G‖+(‖B‖+‖G‖)*‖B-G‖) := by
  let u := ‖A-G‖
  let v := ‖B-G‖
  have hu : 0≤u := norm_nonneg _
  have hv : 0≤v := norm_nonneg _
  have h0 : ‖A-B‖≤u+v := by
    simpa only [u,v,norm_sub_rev G B,sub_add_sub_cancel] using
      (norm_add_le (A-G) (G-B))
  have hA : ‖A‖≤‖G‖+u := by
    dsimp [u]
    simpa only [add_comm G (A-G),sub_add_cancel] using (norm_add_le G (A-G))
  have hB : ‖B‖≤‖G‖+v := by
    dsimp [v]
    simpa only [add_comm G (B-G),sub_add_cancel] using (norm_add_le G (B-G))
  have hu' : u≤‖A‖+‖G‖ := norm_sub_le _ _
  have hv' : v≤‖B‖+‖G‖ := norm_sub_le _ _
  have h1 := mul_le_mul_of_nonneg_right
    (add_le_add_right hB ‖A‖) hu
  have h2 := mul_le_mul_of_nonneg_right
    (add_le_add_right hA ‖B‖) hv
  calc
    _ ≤ (‖A‖+‖B‖)*(u+v) :=
      mul_le_mul_of_nonneg_left h0 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ((‖A‖+‖G‖)*u+(‖B‖+‖G‖)*v)+2*u*v := by
      nlinarith only [h1,h2]
    _ ≤ 2*((‖A‖+‖G‖)*u+(‖B‖+‖G‖)*v) := by
      nlinarith only [sq_nonneg (u-v),mul_le_mul_of_nonneg_right hu' hu,
        mul_le_mul_of_nonneg_right hv' hv]

section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def criticalGaussianWeightedJumpDistance (Q H S : Matrix n n ℂ) : ℝ :=
  ∫ v : ℝ,gaussianParentTimeWeight v*∫ z : ℝ,gaussianWeight z*
    criticalGaussianJumpCutProduct Q H S v z

theorem criticalGaussianWeightedJumpDistance_triangle
    {Q H G : Matrix n n ℂ} (hQ : Q.IsHermitian) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (S : Matrix n n ℂ) {C : ℝ} (hC : 0≤C)
    (h1 : ∀ v z,‖criticalGaussianParentJumpCLM Q S v z‖≤C*(1+Real.exp (z/2+1/4)))
    (h2 : ∀ v z,‖criticalGaussianParentJumpCLM H S v z‖≤C*(1+Real.exp (z/2+1/4)))
    (h3 : ∀ v z,‖criticalGaussianParentJumpCLM G S v z‖≤C*(1+Real.exp (z/2+1/4))) :
    criticalGaussianWeightedJumpDistance Q H S≤
      2*(criticalGaussianWeightedJumpDistance Q G S+criticalGaussianWeightedJumpDistance H G S) := by
  let f (Q H : Matrix n n ℂ) (v z : ℝ) := gaussianWeight z*criticalGaussianJumpCutProduct Q H S v z
  let F (Q H : Matrix n n ℂ) (v : ℝ) := gaussianParentTimeWeight v*∫ z, f Q H v z
  obtain ⟨h12,h12t⟩ := criticalGaussianJumpCutProduct_integrable hQ hH S hC h1 h2
  obtain ⟨h13,h13t⟩ := criticalGaussianJumpCutProduct_integrable hQ hG S hC h1 h3
  obtain ⟨h23,h23t⟩ := criticalGaussianJumpCutProduct_integrable hH hG S hC h2 h3
  have hpt (v z : ℝ) : f Q H v z≤2*(f Q G v z+f H G v z) := by
    have h := criticalWeightedNorm_triangle (criticalGaussianParentJumpCLM Q S v z)
      (criticalGaussianParentJumpCLM H S v z) (criticalGaussianParentJumpCLM G S v z)
    exact (mul_le_mul_of_nonneg_left h (gaussianWeight_pos _).le).trans_eq (by
      dsimp [f,criticalGaussianJumpCutProduct]
      ring)
  have hz (v : ℝ) : (∫ z,f Q H v z) ≤ 2*((∫ z, f Q G v z)+(∫ z,f H G v z)) := by
    have hh := integral_mono (h12 v) (((h13 v).add (h23 v)).const_mul 2) (hpt v)
    change (∫ z,f Q H v z)≤∫ z,2*(f Q G v z+f H G v z) at hh
    rw [integral_const_mul,integral_add (h13 v) (h23 v)] at hh
    exact hh
  have hv (v : ℝ) : F Q H v≤2*(F Q G v+F H G v) :=
    (mul_le_mul_of_nonneg_left (hz v) (gaussianParentTimeWeight_pos _).le).trans_eq (by
      dsimp [F]
      ring)
  have hh := integral_mono h12t ((h13t.add h23t).const_mul 2) hv
  change (∫ v,F Q H v)≤∫ v,2*(F Q G v+F H G v) at hh
  rw [integral_const_mul,integral_add h13t h23t] at hh
  exact hh
end

-- A separate first-shell uniform size bound will be used for the initially
-- zero jump. All strictly positive adjacent radii use the same full model.
theorem tfimCriticalWeightedAdjacentCutError_exp (K g : ℝ) :
    ∃ C θ : ℝ,0≤C ∧ 0<θ ∧
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r : ℕ),2≤r→∀ (a : Fin 3),
      criticalGaussianWeightedJumpDistance
        (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g)
        (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i (r-1)) K g)
        (pauliProposals L (i,a)) ≤ C*Real.exp (-θ*(r:ℝ)) := by
  obtain ⟨C,θ,hC,hθ,hE⟩ := tfimCriticalWeightedJumpCutError_exp K g
  obtain ⟨C₀,C₁,ν,h₀,_,_,hcut⟩ := tfimCriticalDarkJump_cut_pointwise K g
  refine ⟨2*C*(1+Real.exp θ),θ,by positivity,hθ, ?_⟩
  intro L b i r hr a
  let H (r₀ : ℕ) := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r₀) K g
  let Q := hamiltonian L b K g
  let S := pauliProposals L (i,a)
  have hH (r₀ : ℕ) : (H r₀).IsHermitian :=
    isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r₀) K g
  have hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  have hr₁ : 0<r-1 := by omega
  have hr₀ : 0<r := by omega
  have h0 (v z : ℝ) := (hcut L b i r hr₀ a v z).1
  have h1 (v z : ℝ) := (hcut L b i r hr₀ a v z).2.1
  have h2 (v z : ℝ) := (hcut L b i (r-1) hr₁ a v z).2.1
  have ht := criticalGaussianWeightedJumpDistance_triangle (hH r) (hH (r-1)) hQ S h₀ h1 h2 h0
  have hrev (V W : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
      criticalGaussianWeightedJumpDistance V W S = criticalGaussianWeightedJumpDistance W V S := by
    unfold criticalGaussianWeightedJumpDistance criticalGaussianJumpCutProduct
    simp_rw [add_comm, norm_sub_rev]
  have hEr : criticalGaussianWeightedJumpDistance Q (H r) S≤C*Real.exp (-θ*(r:ℝ)) :=
    hE L b i r hr₀ a
  have hEr₁ : criticalGaussianWeightedJumpDistance Q (H (r-1)) S≤C*Real.exp (-θ*((r-1:ℕ):ℝ)) :=
    hE L b i (r-1) hr₁ a
  refine ht.trans ?_
  rw [hrev (H r) Q, hrev (H (r-1)) Q]
  refine (mul_le_mul_of_nonneg_left (add_le_add hEr hEr₁) (by norm_num)).trans_eq ?_
  rw [Nat.cast_sub (by omega : 1≤r),Nat.cast_one,
    show -θ*((r:ℝ)-1)=θ+(-θ*(r:ℝ)) by ring,Real.exp_add]
  ring

end TFIMCKG
