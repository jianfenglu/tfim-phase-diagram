module
public import TFIMCKG.RegionalPhysicalCut
import all TFIMCKG.RegionalPhysicalCut
import all TFIMCKG.RegionalDissipativeCut

/-! Convert a dimension-independent real-time light cone for a list of
proposals to an induced matrix-norm comparison of *the full original*
Gaussian generator, including the coherent correction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
universe u v

/-- Uniform in the physical representation, relative energies of Q,R and
number of proposals. The right side is linear in the number of proposals. -/
theorem gaussian_generator_sensitivity (D ν : ℝ) (hD : 0≤D) (hν : 0≤ν) :
    ∃ θ C : ℝ,0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ {n : Type u} {ι : Type v} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]
      {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (p : ι→Matrix n n ℂ)
      (_hp : ∀i,(p i).IsHermitian) (_hpN : ∀i,‖p i‖≤1) (x : ℝ),0≤x →
    (∀ i t, ‖heisenbergTime Q (p i) t-heisenbergTime R (p i) t‖ ≤
      D*min 1 (Real.exp (-x+ν*|t|))) →
    ‖(gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap -
      (gaussianHeisenbergLinearMap hR p).toContinuousLinearMap‖ ≤
      (Fintype.card ι:ℝ)*C*Real.exp (-θ*x) := by
  let θ := Real.pi/(Real.pi+ν)
  let b := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let c := ‖(gaussianNormalization : ℂ)‖*D * ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let W := ∫ z : ℝ, gaussianWeight z
  let U := ∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|)
  have hb : 0≤b := mul_nonneg (norm_nonneg _) (integral_nonneg fun _=>(Real.exp_pos _).le)
  have hc : 0≤c := mul_nonneg (mul_nonneg (norm_nonneg _) hD) (integral_nonneg fun _=>by positivity)
  have hW : 0≤W := integral_nonneg fun z=>(gaussianWeight_pos z).le
  have hU : 0≤U := integral_nonneg fun _=>by positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0<θ := div_pos Real.pi_pos hden
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  let C₁ := W*Real.exp (1/8)*(2*b*c)*U
  let C₂ := W*(4*b*c)
  have hC₁ : 0≤C₁ := by dsimp only [C₁];positivity
  have hC₂ : 0≤C₂ := by dsimp only [C₂];positivity
  refine ⟨θ,2*C₁+C₂,hθ,hle,by positivity,?_⟩
  intro n ι _ _ _ _ Q R hQ hR p hp hpN x hx ht
  have hf i := gaussianFiltered_cut_bounds hQ hR (p i) hD hν (ht i)
  have bnd (i : ι) : ‖(gaussianNormalization : ℂ)‖*‖p i‖*(∫ t : ℝ, Real.exp (-t^2)) ≤ b := by
    dsimp only [b];grw [hpN i,mul_one]
  have hcoh : ‖gaussianCoherent hQ p-gaussianCoherent hR p‖ ≤
      (Fintype.card ι:ℝ)*C₁*Real.exp (-θ*x) := by
    have h := pCoherentComparison hQ hR p hp hb hc hθ.le hle hv
      (fun i v z=>((hf i).2.2.1 v z).trans (bnd i))
      (fun i v z=>((hf i).2.2.2.1 v z).trans (bnd i)) (fun i v z=>(hf i).2.2.2.2 v z)
    exact h.trans_eq (by dsimp only [C₁,W,U];ring)
  have hdiss (i : ι) (X : Matrix n n ℂ) :
      ‖regionalDissipativeTerm Q (p i) X-regionalDissipativeTerm R (p i) X‖ ≤
        C₂*Real.exp (-θ*x)*‖X‖ := by
    have h₁ (z : ℝ) : ‖gaussianJump Q (p i) z‖ ≤ b := by
      simpa using ((hf i).2.2.1 0 z).trans (bnd i)
    have h₂ (z : ℝ) : ‖gaussianJump R (p i) z‖ ≤ b := by
      simpa using ((hf i).2.2.2.1 0 z).trans (bnd i)
    have hd (z : ℝ) : ‖gaussianJump Q (p i) z-gaussianJump R (p i) z‖ ≤ c*Real.exp (-θ*x) := by
      have hh := ((hf i).2.2.2.2 0 z).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
      simp only [heisenbergTime_zero,abs_zero,mul_zero,add_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hle) hx])) hc)
    have h := dFrequencyComparison hQ hR (p i) X _ _ h₁ h₂ hd
    change ‖regionalDissipativeTerm Q (p i) X-regionalDissipativeTerm R (p i) X‖≤W*(4*b*(c*Real.exp (-θ*x))*‖X‖) at h
    exact h.trans_eq (by dsimp only [C₂];ring)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  change ‖gaussianHeisenbergLinearMap hQ p X-gaussianHeisenbergLinearMap hR p X‖≤_
  rw [gaussianHeisenbergLinearMap_apply hQ p hp,gaussianHeisenbergLinearMap_apply hR p hp]
  let A := gaussianCoherent hQ p-gaussianCoherent hR p
  have he : gaussianHeisenberg hQ p X-gaussianHeisenberg hR p X=
      Complex.I • (A*X-X*A)+∑i,(regionalDissipativeTerm Q (p i) X-regionalDissipativeTerm R (p i) X) := by
    unfold gaussianHeisenberg A regionalDissipativeTerm
    simp only [Matrix.mul_sub,Matrix.sub_mul,smul_sub,Finset.sum_sub_distrib];abel
  have h₁ : ‖Complex.I • (A*X-X*A)‖≤2*((Fintype.card ι:ℝ)*C₁*Real.exp (-θ*x))*‖X‖ := by
    rw [norm_smul,Complex.norm_I,one_mul]
    calc
      _ ≤ ‖A*X‖+‖X*A‖ := norm_sub_le _ _
      _ ≤ ‖A‖*‖X‖+‖X‖*‖A‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ = 2*‖A‖*‖X‖ := by ring
      _ ≤ _ := by gcongr
  have h₂ : ‖∑i,(regionalDissipativeTerm Q (p i) X-regionalDissipativeTerm R (p i) X)‖ ≤
      (Fintype.card ι:ℝ)*(C₂*Real.exp (-θ*x)*‖X‖) := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _=>hdiss i X
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end TFIMCKG
