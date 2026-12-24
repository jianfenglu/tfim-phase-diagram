module
public import TFIMCKG.ExteriorDoubledCutSupport
public import TFIMCKG.ExteriorTransportPerturbation
public import TFIMCKG.ExteriorDoubledCutEnvelope

/-! Literal supported factors and their norm errors in the approximate
commutators used by Proposition 5.5. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_multiplier_norm_le (left : Bool) (A : Matrix n n ℂ) :
    ‖exteriorMultiplier left A‖≤‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  obtain ⟨Z,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  rw [exteriorMultiplier_apply,exterior_gaussianVec_norm_eq_HS,exterior_gaussianVec_norm_eq_HS]
  cases left
  · exact cutHSNorm_mul_right Z A
  · exact cutHSNorm_mul_left A Z

theorem exterior_multiplier_sub (left : Bool) (A B : Matrix n n ℂ) :
    exteriorMultiplier left (A-B) = exteriorMultiplier left A-exteriorMultiplier left B := by
  ext1 z
  obtain ⟨Z,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  change exteriorMultiplier left (A-B) (gaussianVectorizeEquiv n Z)=
    exteriorMultiplier left A (gaussianVectorizeEquiv n Z)-exteriorMultiplier left B (gaussianVectorizeEquiv n Z)
  rw [exteriorMultiplier_apply,exteriorMultiplier_apply,exteriorMultiplier_apply]
  cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.mul_sub,Matrix.sub_mul,map_sub]

def exteriorApproxGibbsSource (Q X : Matrix n n ℂ) (c : ℝ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  let D := gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ)
  (-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D)

theorem exterior_approx_gibbs_source_norm {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (X : Matrix n n ℂ) (c : ℝ) :
    ‖exteriorApproxGibbsSource Q X c‖≤(‖X‖+|c|)/2 := by
  let D := gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ)
  have hd : ‖D‖≤‖X‖+|c| := by
    unfold D
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one]
    exact add_le_add (gibbsSourceScreen_norm_le hQ X) le_rfl
  change ‖(-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D)‖≤_
  rw [norm_smul,show ‖(-1/4:ℂ)‖=(1/4:ℝ) by norm_num]
  have h := (norm_add_le (exteriorMultiplier true D) (exteriorMultiplier false D)).trans
    (add_le_add ((exterior_multiplier_norm_le true D).trans hd)
      ((exterior_multiplier_norm_le false D).trans hd))
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤1/4 by norm_num)
  linarith only [hh]

theorem exterior_gibbs_test_abs_le_norm {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    |((gibbsDensity Q hQ).matrix*X).trace.re|≤‖X‖ := by
  let σ := gibbsDensity Q hQ
  change |(σ.matrix*X).trace.re|≤‖X‖
  rw [Matrix.trace_mul_comm]
  apply (Complex.abs_re_le_norm _).trans
  have h := norm_trace_mul_le_opNorm_mul_traceNorm X σ.matrix
  rwa [matrixTraceNorm_posSemidef_one σ.posDef.posSemidef σ.trace_one,mul_one] at h

theorem exterior_gibbs_source_cut_norm (Q R X : Matrix n n ℂ) (c : ℝ) :
    ‖exteriorApproxGibbsSource Q X c-exteriorApproxGibbsSource R X c‖≤
      ‖gibbsSourceScreen Q X-gibbsSourceScreen R X‖/2 := by
  let D := gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ)
  let E := gibbsSourceScreen R X-(c:ℂ) • (1:Matrix n n ℂ)
  change ‖(-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D)-
    (-1/4:ℂ) • (exteriorMultiplier true E+exteriorMultiplier false E)‖≤_
  have hs : (-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D)-
    (-1/4:ℂ) • (exteriorMultiplier true E+exteriorMultiplier false E) =
      (-1/4:ℂ) • ((exteriorMultiplier true D+exteriorMultiplier false D)-
        (exteriorMultiplier true E+exteriorMultiplier false E)) := by
    ext1 x
    simp [ContinuousLinearMap.smul_apply,smul_sub]
  rw [hs,norm_smul,show ‖(-1/4:ℂ)‖=(1/4:ℝ) by norm_num]
  rw [show (exteriorMultiplier true D+exteriorMultiplier false D)-
    (exteriorMultiplier true E+exteriorMultiplier false E)=
    (exteriorMultiplier true D-exteriorMultiplier true E)+(exteriorMultiplier false D-exteriorMultiplier false E) by abel]
  simp only [←exterior_multiplier_sub]
  have h := (norm_add_le (exteriorMultiplier true (D-E)) (exteriorMultiplier false (D-E))).trans
     (add_le_add (exterior_multiplier_norm_le true (D-E)) (exterior_multiplier_norm_le false (D-E)))
  have he : D-E=gibbsSourceScreen Q X-gibbsSourceScreen R X := by unfold D E;abel
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/4)).trans_eq
  rw [he]
  ring

theorem exterior_gibbs_source_cut_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (Q X : SpinCutMatrix ι) (hQ : Q∈spinCutAlgebra S) (hX : X∈spinCutAlgebra S)
    (c : ℝ) : exteriorDoubledLocalCLM S (exteriorApproxGibbsSource Q X c) := by
  let D := gibbsSourceScreen Q X-(c:ℂ) • (1:SpinCutMatrix ι)
  have hD : D∈spinCutAlgebra S := (spinCutAlgebra S).sub_mem
    (gibbsSourceScreen_mem_spinAlg S Q X hQ hX)
    ((spinCutAlgebra S).smul_mem (spinCutAlgebra S).one_mem _)
  exact exterior_doubled_local_clm_smul
    (exterior_doubled_local_clm_add (exterior_multiplier_exact_paired_support hD true)
      (exterior_multiplier_exact_paired_support hD false)) _

theorem exterior_tfim_ball_contained_collar {L : ℕ} (b : Boundary) (i x : Site L)
    (r ℓ : ℕ) (hrℓ : r+1≤ℓ) (hx : x∈spinLightConeBall b i r) :
    spinLightConeBall b x (ℓ-r-1+1)⊆spinLightConeBall b i ℓ := by
  intro y hy
  apply (mem_spinLightConeBall_iff_dist b i y ℓ).mpr
  have hx' := (mem_spinLightConeBall_iff_dist b i x r).mp hx
  have hy' := (mem_spinLightConeBall_iff_dist b x y (ℓ-r-1+1)).mp hy
  have h := (tfimCutGraph_reachable b i x).dist_triangle_left y
  omega

theorem exterior_heat_eq_of_hamiltonian {Q R : Matrix n n ℂ} (h : Q=R)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) {j : Type*} [Fintype j]
    (p : j→Matrix n n ℂ) (t : ℝ) :
    exteriorDoubledHeatEuclidean hQ p t=exteriorDoubledHeatEuclidean hR p t := by
  subst R
  rfl

theorem exterior_tfim_ball_heat_cut_error (K g : ℝ) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (L : ℕ) (b : Boundary) (i : Site L)
      (r ℓ : ℕ),r+1<ℓ → ∀ (t : ℝ),0≤t →
      let B := spinLightConeBall b i r
      let S := spinLightConeBall b i ℓ
      let hQ := hamiltonian_isHermitian L b K g
      let hR := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
      let p := exteriorTFIMRegionalProposal L B
      ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exterior_common_collar_regional_parent.{0} K g
  refine ⟨C,c,hC,hc,?_⟩
  intro L b i r ℓ hℓ t ht B S hQ hR p
  let E := StarAlgHom.id ℂ (SpinCutMatrix (Site L))
  have hE : Function.Injective E := fun _ _ h=>h
  have hC' (x : Site L) (hx : x∈B) :
      spinLightConeBall b x (ℓ-r-1+1)⊆S := exterior_tfim_ball_contained_collar b i x r ℓ hℓ.le hx
  have hw : 0<ℓ-r-1 := by omega
  have hh := (h L b B S _ hw hC' E hE 0 Matrix.isHermitian_zero
    (fun _ _ _ _=>Commute.zero_left _)).2 t ht
  have hcast : ((ℓ-r-1:ℕ):ℝ)=(ℓ:ℝ)-(r:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have h0 : (0:SpinCutMatrix (Site L)).IsHermitian := Matrix.isHermitian_zero
  let hQ' := (physicalEmbedding_hermitian E hQ).add h0
  let hR' := physicalEmbedding_hermitian E hR
  have hq : E (hamiltonian L b K g)+0=hamiltonian L b K g := by rw [add_zero];rfl
  have hr : E (spinInteriorHamiltonian (bonds L b) S K g)=spinInteriorHamiltonian (bonds L b) S K g := rfl
  change ‖exteriorDoubledHeatEuclidean hQ' p t-exteriorDoubledHeatEuclidean hR' p t‖≤
    t*(B.card:ℝ)*C*Real.exp (-c*((ℓ-r-1:ℕ):ℝ)) at hh
  rw [exterior_heat_eq_of_hamiltonian hq hQ' hQ p t,
    exterior_heat_eq_of_hamiltonian hr hR' hR p t,hcast] at hh
  exact hh

end TFIMCKG
