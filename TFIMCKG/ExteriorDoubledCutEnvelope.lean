module
public import TFIMCKG.ExteriorHeatVectorCoords
public import TFIMCKG.ExteriorTiltedVectorApprox
public import TFIMCKG.RegionalDuhamel

/-! Gaussian parent and doubled heat cutoff from a real-time envelope.
Only the number of actual proposals enters the prefactor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_doubled_heat_eq_generator_exp {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (t : ℝ) :
    exteriorDoubledHeatEuclidean hQ p t =
      NormedSpace.exp (t • (gaussianVectorGenerator hQ p).toContinuousLinearMap) := by
  ext1 v
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective v
  have hM : (Matrix.toEuclideanCLM (𝕜:=ℂ)
      (exteriorParentEuclideanMatrix hQ p)) = -(gaussianVectorGenerator hQ p).toContinuousLinearMap := by
    ext1 z
    exact transportEuclideanMatrix_action (-gaussianVectorGenerator hQ p) z
  have he := exterior_purificationHeatAction_exp (exteriorParentEuclideanMatrix hQ p) t
    (gaussianVectorizeEquiv _ X)
  simp only [hM,Complex.ofReal_neg,smul_neg,neg_smul,neg_neg] at he
  rw [exteriorDoubledHeatEuclidean_apply,←exterior_parent_vector_heat hQ p t X]
  exact he

theorem exterior_doubled_generator_semigroup_contraction {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (hn : ∀i,‖p i‖≤1) (t : ℝ) (ht : 0≤t) :
    ‖NormedSpace.exp (t • (gaussianVectorGenerator hQ p).toContinuousLinearMap)‖≤1 := by
  rw [←exterior_doubled_heat_eq_generator_exp hQ p]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective v
  rw [one_mul,exteriorDoubledHeatEuclidean_apply,exterior_gaussianVec_norm_eq_HS,exterior_gaussianVec_norm_eq_HS]
  have h := exterior_parent_heat_hs_contraction hQ p hp hn t ht X
  exact (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_sq (cutHSNorm_nonneg _))

theorem exterior_doubled_semigroup_cut_error {Q R : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (p : j→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1) (t : ℝ) (ht : 0≤t) :
    let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
    let H := (gaussianVectorGenerator hR p).toContinuousLinearMap
    ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤t*‖G-H‖ := by
  intro G H
  rw [exterior_doubled_heat_eq_generator_exp,exterior_doubled_heat_eq_generator_exp]
  exact regional_contractive_exp_sub_le G H t ht
    (fun s hs=> exterior_doubled_generator_semigroup_contraction hQ p hp hn s hs.1)
    (fun s hs=> exterior_doubled_generator_semigroup_contraction hR p hp hn s hs.1)

universe uOuter uProposal

theorem exterior_doubled_cut_from_real_time {D ν : ℝ} (hD : 0≤D) (hν : 0≤ν) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧
      ∀ {n : Type uOuter} {j : Type uProposal} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]
        {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
        (p : j→Matrix n n ℂ) (_hp : ∀i,(p i).IsHermitian) (_hn : ∀i,‖p i‖≤1)
        (r : ℕ)
        (_h : ∀ i t, ‖heisenbergTime Q (p i) t-heisenbergTime R (p i) t‖≤
          D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|))),
        let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
        let H := (gaussianVectorGenerator hR p).toContinuousLinearMap
        ‖G-H‖≤(Fintype.card j:ℝ)*C*Real.exp (-c*(r:ℝ)) ∧
        ∀ t : ℝ, 0≤t → ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤
          t*(Fintype.card j:ℝ)*C*Real.exp (-c*(r:ℝ)) := by
  let c := Real.pi/(Real.pi+ν)
  let B := ‖(gaussianNormalization:ℂ)‖*∫ t:ℝ, Real.exp (-t^2)
  let A := ‖(gaussianNormalization:ℂ)‖*D*∫ t:ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let F := ∫ z : ℝ, gaussianWeight z*(1+Real.exp (z/2+1/4))^2
  let T := ∫ v : ℝ, 2*Real.exp (-(2*Real.pi-c*ν)*|v|)
  let C := 2*B*A*F*T*Real.exp c
  have hB : 0≤B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _=>(Real.exp_pos _).le)
  have hA : 0≤A := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _=> by positivity)
  have hF : 0≤F := integral_nonneg fun z=> mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _)
  have hT : 0≤T := integral_nonneg fun _=> by positivity
  have hC : 0≤C := by unfold C; positivity
  have hc : 0<c := by unfold c; positivity
  refine ⟨C,c,hC,hc,?_⟩
  intro n j _ _ _ _ Q R hQ hR p hp hn r h G H
  let d := (Fintype.card j:ℝ)*C*Real.exp (-c*(r:ℝ))
  have hd : 0≤d := by unfold d; positivity
  have hform (Y : Matrix n n ℂ) :
      |gaussianParentForm Q p Y-gaussianParentForm R p Y|≤d*gaussianHSNormSq Y := by
    have hi (i : j) :
        |gaussianParentProposalForm Q (p i) Y-gaussianParentProposalForm R (p i) Y|≤
          C*Real.exp (-c*(r:ℝ))*gaussianHSNormSq Y := by
      have he := (gaussianParent_cut_of_realTime hQ hR (p i) Y hD hν (h i)).2
      let B' := (‖(gaussianNormalization:ℂ)‖*‖p i‖)*∫ t:ℝ, Real.exp (-t^2)
      change _≤(2*B'*A*gaussianHSNormSq Y)*F*(T*Real.exp (-c*((r:ℝ)-1))) at he
      have hb : B'≤B := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (hn i)) (integral_nonneg fun _=>(Real.exp_pos _).le)
      have hn' : 0≤gaussianHSNormSq Y := gaussianHSNormSq_nonneg Y
      have h' : Real.exp (-c*((r:ℝ)-1))=Real.exp c*Real.exp (-c*(r:ℝ)) := by
        rw [←Real.exp_add]
        congr 1
        ring
      apply he.trans
      rw [h']
      calc
        _ ≤ (2*B*A*gaussianHSNormSq Y)*F*(T*(Real.exp c*Real.exp (-c*(r:ℝ)))) := by gcongr
        _ = _ := by unfold C; ring
    unfold gaussianParentForm
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (fun i _=>hi i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold d
    ring
  have hG : ‖G-H‖≤d := by
    have hf := gaussianVectorGenerator_norm_sub_of_parent hQ hR p hp hd hform
    simpa only [map_sub] using hf
  refine ⟨hG,fun t ht=>?_⟩
  have hh := exterior_doubled_semigroup_cut_error hQ hR p hp hn t ht
  exact hh.trans ((mul_le_mul_of_nonneg_left hG ht).trans_eq (by unfold d; ring))

end TFIMCKG
