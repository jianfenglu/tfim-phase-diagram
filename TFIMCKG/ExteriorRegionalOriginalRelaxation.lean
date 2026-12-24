module
public import TFIMCKG.ExteriorRegionalCutRelaxation
public import TFIMCKG.ExteriorRegionalLPPLObserverGeometry
public import TFIMCKG.ExteriorRegionalUniformAmbientCut

/-! Proposition 5.7 on the full original observable dynamics: only the
named physical LPPL envelope on the fixed-size observer is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option maxHeartbeats 1200000 in
theorem exterior_regional_original_relaxation_scalar
    (M k clock F α : ℝ) (hM : 0≤M) (hk : 0≤k) (hclock : 200*k+20≤clock) (hF : 0≤F) (hα : 0<α) :
    ∃ c C : ℝ,0<c ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → exteriorVarFinalConstant K g≤k →
    ∀ (L : ℕ) (b : Boundary) (x y : Site L) (R₀ R : ℕ),0<R₀ → 2*R₀≤R →
      y∈spinLightConeBall b x (R/2) →
    ∀ (X : SpinCutMatrix (Site L)),X.IsHermitian → ‖X‖=1 →
    (∀j : ℕ,
      let W := spinLightConeBall b y (exteriorDyadicRadius R₀ j)
      let E := exteriorRegisterReindex (spinRegisterSplit W)
      let Q := hamiltonian L b K g
      exteriorTiltTestEnvelope (E Q) (physicalEmbedding_hermitian E.toStarAlgHom (hamiltonian_isHermitian L b K g))
        (E X) (F*Real.exp (-α*(exteriorDyadicRadius R₀ j:ℝ)))) →
    ∀ t : ℝ, Real.exp (clock*(1+(R:ℝ))^4)≤t →
    let hQ := hamiltonian_isHermitian L b K g
    let B := spinLightConeBall b x R
    let p := exteriorTFIMRegionalProposal L B
    let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let σ := gibbsDensity (hamiltonian L b K g) hQ
    ‖NormedSpace.exp (t • G) X-((X*σ.matrix).trace) • 1‖≤C*Real.exp (-c*(R:ℝ)) := by
  obtain ⟨B,c₁,hB,hc₁,hCut⟩ := exterior_regional_uniform_ambient_cut.{0} M hM
  have hclock₀ : 0≤clock := by linarith only [hclock,hk]
  obtain ⟨n,hn,hfee⟩ := exterior_regional_quartic_collar_price c₁ clock hc₁ hclock₀
  obtain ⟨N,w,hw,hSelected⟩ := exterior_regional_selected_physical_cut.{0} M k hM hk n
  let v := (((3+2*N)^2:ℕ):ℝ)
  let P := v*(2*Real.log 2+10*M)
  let S := Real.exp 1*(1+v*((5/2)*Real.log 2+5*M))
  let A := 2*S+Real.sqrt (2*(1+Real.sqrt P))
  let c := min (1/2:ℝ) (α/6)
  let C := A+F+9*B
  have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0≤A := by unfold A S; positivity
  refine ⟨c,C,lt_min (by norm_num) (by positivity),by unfold C;positivity,?_⟩
  intro K g hKg hVar L b x y R₀ R hR₀ hR hy X hX hNorm hLPPL t ht hQ W p G σ
  let D := spinLightConeBall b x (R+w R)
  let T := Real.exp (clock*(1+(R:ℝ))^4)
  let μ := (X*σ.matrix).trace.re
  let U := (gaussianHeisenbergLinearMap (isHermitian_spinInteriorHamiltonian (bonds L b) D K g) p).toContinuousLinearMap
  have hR₁ : 1≤R := by omega
  obtain ⟨hWD,_,hPad,hSize,h41⟩ := hSelected K g hKg hVar L b x R R hR₁ le_rfl
  have hmu : (μ:ℂ)=(X*σ.matrix).trace := exterior_regional_hermitian_trace_pair_real hX σ.posDef.isHermitian
  have hOnCut := exterior_regional_cut_relaxation_at_clock b K g M v (4*k) clock hM hKg
    (by positivity) (by positivity) (by linarith only [hclock]) x R hR₁ D hSize X hX hNorm μ
    (F*Real.exp (-(α/6)*(R:ℝ))) hWD h41
    (by rw [hmu]; exact exterior_regional_cut_half_observer_bias b K g x y R₀ R hR₀ hR hy D hPad X hX F α hF hα hLPPL)
  change ‖NormedSpace.exp (T • U) X-(μ:ℂ) • 1‖≤
    A*Real.exp (-(R:ℝ)/2)+F*Real.exp (-(α/6)*(R:ℝ)) at hOnCut
  let r := w R-1
  have hr : 0<r := by have h := (hw R).1; unfold r;omega
  have hcoll (z : Site L) (hz : z∈W) : spinLightConeBall b z (r+1)⊆D := by
    have hWidth : R+1≤R+w R := by have h := (hw R).1;omega
    have he : r+1=(R+w R)-R-1+1 := by unfold r;omega
    rw [he]
    exact exterior_tfim_ball_contained_collar b x z R (R+w R) hWidth hz
  let J := StarAlgHom.id ℂ (SpinCutMatrix (Site L))
  have hG := (hCut K g hKg L b W D r hr hcoll J (fun _ _ h=>h) 0 Matrix.isHermitian_zero
    (fun _ _ _ _=>Commute.zero_left _)).2 T (Real.exp_pos _).le
  have hCutNorm : ‖NormedSpace.exp (T • G)-NormedSpace.exp (T • U)‖≤
      T*(W.card:ℝ)*B*Real.exp (-c₁*(r:ℝ)) := by
    let hG' := (physicalEmbedding_hermitian J hQ).add (Matrix.isHermitian_zero (n:=SpinConfig (Site L)) (α:=ℂ))
    let hU' := physicalEmbedding_hermitian J (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
    let p' (i : W×Fin 3) := J (pauliProposals L (i.1.1,i.2))
    have hp : p'=p := rfl
    have hObs (Q S : SpinCutMatrix (Site L)) (hQ : Q.IsHermitian) (hS : S.IsHermitian) (e : Q=S) :
        (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap=
          (gaussianHeisenbergLinearMap hS p).toContinuousLinearMap := by subst S; rfl
    have he : J (hamiltonian L b K g)+0=hamiltonian L b K g := by
      change hamiltonian L b K g+0=hamiltonian L b K g
      exact add_zero _
    have hE : (gaussianHeisenbergLinearMap hG' p').toContinuousLinearMap=G := by
      rw [hp]
      exact hObs _ _ hG' hQ he
    have hU : (gaussianHeisenbergLinearMap hU' p').toContinuousLinearMap=U := by rw [hp]; rfl
    change ‖NormedSpace.exp (T • (gaussianHeisenbergLinearMap hG' p').toContinuousLinearMap)-
      NormedSpace.exp (T • (gaussianHeisenbergLinearMap hU' p').toContinuousLinearMap)‖≤_ at hG
    rwa [hE,hU] at hG
  have hFee : ‖NormedSpace.exp (T • G)-NormedSpace.exp (T • U)‖≤9*B*Real.exp (-(R:ℝ)) := by
    have hcard : (W.card:ℝ)≤(2*(R:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x R
    have hrn : n*(1+R)^4≤r := by have h := (hw R).1; unfold r;omega
    apply hCutNorm.trans
    calc _ ≤ T*(2*(R:ℝ)+1)^2*B*Real.exp (-c₁*(r:ℝ)) := by gcongr
         _ = B*(T*(2*(R:ℝ)+1)^2*Real.exp (-c₁*(r:ℝ))) := by ring
         _ ≤ B*(9*Real.exp (-(R:ℝ))) := mul_le_mul_of_nonneg_left (hfee R r hrn) hB
         _ = _ := by ring
  have hCutX := ((NormedSpace.exp (T • G)-NormedSpace.exp (T • U)).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right hFee (norm_nonneg _))
  rw [hNorm,mul_one] at hCutX
  have hT : ‖NormedSpace.exp (T • G) X-(μ:ℂ) • (1:SpinCutMatrix (Site L))‖≤
      9*B*Real.exp (-(R:ℝ))+(A*Real.exp (-(R:ℝ)/2)+F*Real.exp (-(α/6)*(R:ℝ))) := by
    have he : NormedSpace.exp (T • G) X-(μ:ℂ) • (1:SpinCutMatrix (Site L))=
        ((NormedSpace.exp (T • G)-NormedSpace.exp (T • U)) X)+
          (NormedSpace.exp (T • U) X-(μ:ℂ) • 1) := by
      change _=(NormedSpace.exp (T • G) X-NormedSpace.exp (T • U) X)+_; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hCutX hOnCut)
  rw [←hmu]
  apply (exterior_regional_unital_later hQ p (fun _=>pauliProposals_isHermitian L _)
    (Real.exp_pos _).le ht X (μ:ℂ)).trans
  apply hT.trans
  have hr₀ : 0≤(R:ℝ) := by positivity
  have h₁e := Real.exp_le_exp.mpr (show -(R:ℝ)≤-c*(R:ℝ) by
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (α/6)) hr₀,hr₀])
  have h₂e := Real.exp_le_exp.mpr (show -(R:ℝ)/2≤-c*(R:ℝ) by
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (α/6)) hr₀])
  have h₃e := Real.exp_le_exp.mpr (show -(α/6)*(R:ℝ)≤-c*(R:ℝ) by
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (α/6)) hr₀])
  calc _ ≤ (9*B)*Real.exp (-c*(R:ℝ))+(A*Real.exp (-c*(R:ℝ))+F*Real.exp (-c*(R:ℝ))) := by gcongr
       _ = _ := by unfold C;ring

end TFIMCKG
