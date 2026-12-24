module
public import TFIMCKG.CriticalTFIMDarkCenterObservable
public import TFIMCKG.CriticalDarkHeatClustering
public import TFIMCKG.CriticalDarkHeatCenterComparison
public import TFIMCKG.CriticalDarkHeatSumLift
public import TFIMCKG.CriticalDarkNativeParentForce
public import TFIMCKG.CriticalDarkMagneticSupport
public import TFIMCKG.CriticalDarkPhysicalIntegral
public import TFIMCKG.CriticalDarkPositiveHeat

/-! Deliver the literal separated heat moment assumption to the existing
all-field critical spectral filter. The same native parent parameters
and boundary conditions are retained in every identity. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory NormedSpace
open scoped Classical BigOperators InnerProductSpace CStarAlgebra

set_option maxHeartbeats 2000000 in
theorem tfim_separated_native_heat_moments (K g : ℝ) :
    TFIMSeparatedHeatMomentBound K g := by
  obtain ⟨C,v,a,hC,hv,ha,hObs⟩ := criticalTFIMDarkCenterObservable_uniform K g
  obtain ⟨U,c,hU,hc,hForce⟩ := criticalNativeParent_restricted_force K g
  let α := min (a/3) c
  have hα : 0<α := lt_min (by linarith) hc
  refine ⟨C+U,v+1,α,add_nonneg hC hU,by linarith,hα,?_⟩
  intro L b x y k
  let Ω := tfimGaussianGibbsVector L b K g
  let A := physicalMagneticRead x
  let B := physicalMagneticRead y
  let t : ℝ := k
  have ht : 0≤t := by positivity
  let d : ℝ := ((tfimCutGraph L b).dist x y:ℝ)
  let S : Finset (Site L) := Finset.univ.filter
    (fun z=>((tfimCutGraph L b).dist y z:ℝ)≤d/3)
  let P := tfimCriticalHeatParent L b K g
  let Q := ∑ z∈S,tfimSiteParent L b K g z
  let D := criticalTFIMCenterAuxGen L b K g S
  let R := criticalTFIMCenterAuxGen L b K g Finset.univ
  let J (z : Site L) (p : Fin 3×(ℝ×ℝ)) := tfimCriticalDarkJump L b K g z p.1 p.2.1 p.2.2
  let μ (_ : Site L) := criticalGaussianPauliClockMeasure
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hA : ‖A Ω‖≤1 := ((A.le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm _))
  have hB : ‖B Ω‖≤1 := ((B.le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm _))
  have hMark (z : Site L) :
      Integrable (fun p=>star (J z p)*J z p) (μ z) ∧
        criticalAuxDarkIntegralParent (μ z) (J z)=tfimSiteParent L b K g z :=
    tfimCriticalDarkIntegralParent_eq_siteParent L b K g z
  have hD (z : Site L) :
      Integrable (fun p=>criticalAuxDarkJump (J z p)) (μ z) := by
    let N := exteriorLRBallSaturation (L:=L) b
    let S' := criticalTFIMDarkCutMatrixFamily L b K g z N
    have h := criticalPhysicalCutGen_integrable (μ z) S'
      (criticalTFIMDarkCutMatrixFamily_integrable L b K g z N).1
    refine h.congr ?_
    exact ae_of_all _ fun p=>congrArg criticalAuxDarkJump
      (criticalTFIMDarkCutMatrixFamily_saturated L b K g z N le_rfl p)
  have hVac (z : Site L) : ∀ᵐ p ∂μ z,J z p Ω=0 := by
    exact ae_of_all _ fun p=>tfimCriticalDarkJump_dark L b K g z p.1 p.2.1 p.2.2
  have hHeat (S' : Finset (Site L)) :
      criticalDissipativeEndExp (t•criticalTFIMCenterAuxGen L b K g S') B Ω=
        criticalDissipativeEndExp (t•(-(∑ z∈S',tfimSiteParent L b K g z))) (B Ω) := by
    have h := criticalAuxDarkSumIntegralHeat_intertwines S' μ J B Ω
      (fun z _=>hVac z) (fun z _=>hD z) (fun z _=>(hMark z).1) t
    simp_rw [fun z=>(hMark z).2] at h
    exact h
  have hHfull : criticalDissipativeEndExp (t•R) B Ω=criticalDissipativeEndExp (t•(-P)) (B Ω) := by
    rw [show P=∑ z,tfimSiteParent L b K g z from tfimCriticalHeatParent_eq_site_sum L b K g]
    exact hHeat Finset.univ
  have hHnear : criticalDissipativeEndExp (t•D) B Ω=criticalDissipativeEndExp (t•(-Q)) (B Ω) := hHeat S
  have hQp : Q.IsPositive := by
    apply ContinuousLinearMap.isPositive_sum
    intro z _
    rw [←(hMark z).2]
    exact criticalAuxDarkIntegralParent_pos (μ z) (J z) (hMark z).1
  have hSnear (z : Site L) (hz : z∈S) : ((tfimCutGraph L b).dist y z:ℝ)≤d/3 :=
    (Finset.mem_filter.mp hz).2
  have hSfar (z : Site L) (hz : z∉S) : d/3≤((tfimCutGraph L b).dist z y:ℝ) := by
    rw [SimpleGraph.dist_comm]
    exact le_of_not_ge (fun he=>hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  have hforce : ‖Q (A Ω)‖≤U*Real.exp (-c*d) := hForce L b x y S hSnear
  have hComp : ‖criticalDissipativeEndExp (t•R) B-criticalDissipativeEndExp (t•D) B‖≤
      t*(C*Real.exp (v*t-a*(d/3))) := by
    apply (hObs L b S y (d/3) hSfar B (criticalPhysicalMagneticRead_support y) t ht).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (physicalMagneticRead_norm y))
        (Real.exp_nonneg _)) ht
  have hMove := criticalDarkHeat_cross_move_bound (H:=TFIMCellHilbert L) P Q D R Ω A B
    t _ ht hHfull hHnear hComp (criticalPositiveHeat_symm_and_contract Q hQp t ht).1
    (fun u hu=>(criticalPositiveHeat_symm_and_contract Q hQp u hu).2)
  have hN : criticalDissipativeEndExp (-P)^k=criticalDissipativeEndExp (t•(-P)) :=
    criticalDissipativeEndExp_nat P k
  change ‖inner ℂ (A Ω) ((criticalDissipativeEndExp (-P)^k) (B Ω))-inner ℂ (A Ω) (B Ω)‖≤_
  rw [hN]
  apply hMove.trans
  rw [hΩ,mul_one]
  have hd : 0≤d := by dsimp [d]; positivity
  have ha' : Real.exp (v*t-a*(d/3))≤Real.exp (v*t-α*d) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (a/3) c) hd]
  have hc' : Real.exp (-c*d)≤Real.exp (v*t-α*d) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (a/3) c) hd,mul_nonneg hv ht]
  have hT : t≤Real.exp t := by linarith [Real.add_one_le_exp t]
  have hZ : 0≤t*(C*Real.exp (v*t-a*(d/3))) := by positivity
  calc
    _ ≤ t*(C*Real.exp (v*t-a*(d/3)))+t*(U*Real.exp (-c*d)) :=
      add_le_add (mul_le_of_le_one_left hZ hA)
        ((mul_le_of_le_one_right (by positivity) hB).trans
          (mul_le_mul_of_nonneg_left hforce ht))
    _ ≤ t*(C*Real.exp (v*t-α*d))+t*(U*Real.exp (v*t-α*d)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha' hC) ht)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' hU) ht)
    _ = t*((C+U)*Real.exp (v*t-α*d)) := by ring
    _ ≤ Real.exp t*((C+U)*Real.exp (v*t-α*d)) :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by
      rw [show (v+1)*t-α*((tfimCutGraph L b).dist y x:ℝ)=t+(v*t-α*d) by
        dsimp [d]; rw [show (tfimCutGraph L b).dist y x=(tfimCutGraph L b).dist x y from SimpleGraph.dist_comm]; ring,
        Real.exp_add]
      ring

end TFIMCKG
