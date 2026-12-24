module
public import TFIMCKG.CriticalTFIMDarkCutIntegrable
public import TFIMCKG.CriticalDissipativeJumpError
public import TFIMCKG.CriticalDissipativePhysicalInfluenceCore
public import TFIMCKG.CriticalGaussianAdjacentCutWeight
import all TFIMCKG.GaussianLocalParent

/-! Exact integrated adjacent jump differences in the original
normalization. The first shell is paid separately from positive-radius
pairs, with a finite squared jump amplitude. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator CStarAlgebra BigOperators

private theorem criticalGaussianClock_scalar_envelope
    (f : Fin 3×(ℝ×ℝ)→ℝ) (hf : Continuous f) (Q : ℝ) (_hQ : 0≤Q)
    (h : ∀ a v z,‖f (a,v,z)‖≤Q*(1+Real.exp (z/2+1/4))^2) :
    Integrable f criticalGaussianPauliClockMeasure := by
  apply criticalGaussianPauliClock_integrable_of_slices f hf.aestronglyMeasurable
  intro a
  rw [criticalGaussianClock_integrable_iff]
  let F (z : ℝ) := Q*(gaussianWeight z*(1+Real.exp (z/2+1/4))^2)
  have hF : Integrable F := integrable_gaussianCutFrequency.const_mul _
  have hmaj := integrable_gaussianParentTimeWeight.mul_prod hF
  rw [←Measure.volume_eq_prod] at hmaj
  have hw : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  have hf' : Continuous fun p : ℝ×ℝ=>f (a,p) := hf.comp (continuous_const.prodMk continuous_id)
  refine hmaj.mono' (((continuous_gaussianParentTimeWeight.comp continuous_fst).mul
    (hw.comp continuous_snd)).smul hf').aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (h a p.1 p.2)
    (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)).trans_eq
    (by dsimp [F]; ring)

def criticalTFIMCutClockGen (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) : CriticalPhysicalGen (Site L) :=
  criticalPhysicalCutGen (fun _=>criticalGaussianPauliClockMeasure)
    (criticalTFIMDarkCutMatrixFamily L b K g) x r

theorem criticalTFIMDarkCutShell_error (K g : ℝ) :
    ∃ C a : ℝ,0≤C ∧ 0<a ∧ ∀ L (b : Boundary) (x : Site L) (r : ℕ),
      ‖criticalTFIMCutClockGen L b K g x (r+1)-criticalTFIMCutClockGen L b K g x r‖≤
        C*Real.exp (-a*(r:ℝ)) := by
  obtain ⟨A,a,hA,ha,hErr⟩ := tfimCriticalWeightedAdjacentCutError_exp K g
  obtain ⟨B,_,_,hB,_,_,hCut⟩ := tfimCriticalDarkJump_cut_pointwise K g
  let E := ∫ v : ℝ,gaussianParentTimeWeight v
  let F := ∫ z : ℝ,gaussianWeight z*(1+Real.exp (z/2+1/4))^2
  have hE : 0≤E := integral_nonneg fun v=>(gaussianParentTimeWeight_pos v).le
  have hF : 0≤F := integral_nonneg fun z=>mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _)
  refine ⟨max (12*A) (12*B^2*E*F),a,by positivity,ha,?_⟩
  intro L b x r
  let J (k : ℕ) (p : Fin 3×(ℝ×ℝ)) :=
    exteriorLRPairedMap (Site L) (criticalTFIMDarkCutMatrixFamily L b K g x k p)
  let μ := criticalGaussianPauliClockMeasure
  have hc (k : ℕ) : Continuous (J k) :=
    (criticalDissipativePairedCLE (Site L)).continuous.comp
      (criticalTFIMDarkCutMatrixFamily_continuous L b K g x k)
  have hInt (k : ℕ) : Integrable (fun p=>criticalAuxDarkJump (J k p)) μ :=
    criticalPhysicalCutGen_integrable μ (criticalTFIMDarkCutMatrixFamily L b K g x k)
      (criticalTFIMDarkCutMatrixFamily_integrable L b K g x k).1
  let M (z : ℝ) := B*(1+Real.exp (z/2+1/4))
  have hm (z : ℝ) : 0≤M z := mul_nonneg hB (by positivity)
  have hb (k : ℕ) (p : Fin 3×(ℝ×ℝ)) : ‖J k p‖≤M p.2.2 := by
    by_cases hk : k=0
    · subst k
      simp only [J,criticalTFIMDarkCutMatrixFamily_zero,map_zero,norm_zero]
      exact hm _
    · rw [show J k p=tfimCriticalDarkCutJump L b K g x k p.1 p.2.1 p.2.2
        from criticalTFIMDarkCutMatrixFamily_action L b K g x k (Nat.pos_of_ne_zero hk) p]
      exact (hCut L b x k (Nat.pos_of_ne_zero hk) p.1 p.2.1 p.2.2).2.1
  let f (p : Fin 3×(ℝ×ℝ)) :=
    4*(‖J (r+1) p‖+‖J r p‖)*‖J (r+1) p-J r p‖
  have hf : Continuous f := (continuous_const.mul ((hc _).norm.add (hc _).norm)).mul
    ((hc _).sub (hc _)).norm
  have hfI : Integrable f μ := by
    apply criticalGaussianClock_scalar_envelope f hf (16*B^2) (by positivity)
    intro a' v z
    let p : Fin 3×(ℝ×ℝ) := (a',v,z)
    have h1 : ‖J (r+1) p‖+‖J r p‖≤2*M z := by
      have hi := add_le_add (hb (r+1) p) (hb r p)
      change ‖J (r+1) p‖+‖J r p‖≤M z+M z at hi
      linarith
    have h2 := (norm_sub_le (J (r+1) p) (J r p)).trans h1
    change ‖f p‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
  have hD := criticalAuxDarkJump_integrated_difference_le μ (J (r+1)) (J r) f
      (hInt _) (hInt _) hfI (ae_of_all _ fun _=>le_rfl)
  apply hD.trans
  rw [criticalGaussianPauliClock_integral_iterated f hfI]
  by_cases hr : r=0
  · subst r
    have hfz (a' : Fin 3) (v z : ℝ) :
        f (a',v,z)≤4*B^2*(1+Real.exp (z/2+1/4))^2 := by
      have hZero : J 0 (a',v,z)=0 := by
        simp only [J,criticalTFIMDarkCutMatrixFamily_zero,map_zero]
      dsimp [f]
      rw [hZero,norm_zero,add_zero,sub_zero]
      have h₁ := hb 1 (a',v,z)
      have h₂ := mul_le_mul h₁ h₁ (norm_nonneg _) (hm z)
      calc
        _ = 4*(‖J 1 (a',v,z)‖*‖J 1 (a',v,z)‖) := by ring
        _ ≤ 4*(M z*M z) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
        _ = _ := by dsimp only [M]; ring
    let p₀ (p : Fin 3×(ℝ×ℝ)) := 4*B^2*(1+Real.exp (p.2.2/2+1/4))^2
    have hp₀ : Integrable p₀ μ := by
      apply criticalGaussianClock_scalar_envelope p₀ (by unfold p₀; fun_prop) (4*B^2) (by positivity)
      intro j v z
      change ‖4*B^2*(1+Real.exp (z/2+1/4))^2‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [←criticalGaussianPauliClock_integral_iterated f hfI]
    have hb₀ : (∫ p,f p ∂μ)≤∫ p,p₀ p ∂μ :=
      integral_mono_ae hfI hp₀ (ae_of_all _ fun ⟨j,v,z⟩=>hfz j v z)
    apply hb₀.trans
    rw [criticalGaussianPauliClock_integral_iterated p₀ hp₀]
    have hv (j : Fin 3) (v : ℝ) :
        (∫ z : ℝ,gaussianWeight z•p₀ (j,v,z))=4*B^2*F := by
      unfold F
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by dsimp [p₀,smul_eq_mul]; ring
    have hj (j : Fin 3) :
        (∫ v : ℝ,gaussianParentTimeWeight v•(∫ z : ℝ,gaussianWeight z•p₀ (j,v,z)))=
          (4*B^2*F)*E := by
      simp_rw [hv,smul_eq_mul]
      rw [integral_mul_const]
      exact mul_comm _ _
    simp_rw [hj]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_zero,
      mul_zero,Real.exp_zero,mul_one]
    refine le_trans ?_ (le_max_right _ _)
    ring_nf
    exact le_rfl
  · have hr0 : 0<r := Nat.pos_of_ne_zero hr
    have hA' (j : Fin 3) : (∫ v : ℝ,gaussianParentTimeWeight v •
        (∫ z : ℝ,gaussianWeight z • f (j,v,z)))≤4*A*Real.exp (-a*((r+1:ℕ):ℝ)) := by
      let H (k : ℕ) := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x k) K g
      let S := pauliProposals L (x,j)
      have hf' (v z : ℝ) : f (j,v,z)=4*criticalGaussianJumpCutProduct (H (r+1)) (H r) S v z := by
        have h₁ := criticalTFIMDarkCutMatrixFamily_action L b K g x (r+1) (by omega) (j,v,z)
        have h₂ := criticalTFIMDarkCutMatrixFamily_action L b K g x r hr0 (j,v,z)
        change J (r+1) (j,v,z)=_ at h₁
        change J r (j,v,z)=_ at h₂
        simp only [f,h₁,h₂,tfimCriticalDarkCutJump,criticalGaussianJumpCutProduct,H,S,mul_assoc]
      simp_rw [hf',smul_eq_mul]
      simp_rw [show ∀ v z : ℝ,gaussianWeight z*(4*criticalGaussianJumpCutProduct (H (r+1)) (H r) S v z)=
        4*(gaussianWeight z*criticalGaussianJumpCutProduct (H (r+1)) (H r) S v z) from fun _ _=>by ring,
        integral_const_mul]
      rw [show (∫ v : ℝ,gaussianParentTimeWeight v*(4*∫ z : ℝ,
          gaussianWeight z*criticalGaussianJumpCutProduct (H (r+1)) (H r) S v z))=
        4*criticalGaussianWeightedJumpDistance (H (r+1)) (H r) S by
        unfold criticalGaussianWeightedJumpDistance
        rw [←integral_const_mul]; apply integral_congr_ae; exact ae_of_all _ fun v=>by ring]
      have hn : r+1-1=r := by omega
      have he := hErr L b x (r+1) (by omega) j
      rw [hn] at he
      exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring)
    calc
      _ ≤ ∑ _j : Fin 3,4*A*Real.exp (-a*((r+1:ℕ):ℝ)) :=
        Finset.sum_le_sum fun j _=>hA' j
      _ = (12*A)*Real.exp (-a*((r+1:ℕ):ℝ)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num; ring
      _ ≤ (12*A)*Real.exp (-a*(r:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hi : (r:ℝ)≤((r+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ r
        exact mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr ha.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end TFIMCKG
