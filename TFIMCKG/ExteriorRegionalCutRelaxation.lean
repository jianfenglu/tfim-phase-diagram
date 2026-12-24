module
public import TFIMCKG.ExteriorRegionalPlainCutEvolution
public import TFIMCKG.ExteriorRegionalUniformCutAbsorption

/-! Proposition 5.7 on the literal cut, at the physical late clock. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ}

theorem exterior_regional_cut_relaxation_at_clock
    (b : Boundary) (K g M v c₄ clock : ℝ) (hM₀ : 0≤M) (hM : max |K| |g|≤M)
    (hv : 0≤v) (hc₄ : 0≤c₄) (hclock : 50*c₄+20≤clock)
    (x : Site L) (R : ℕ) (hR : 1≤R) (D : Finset (Site L))
    (hSize : (D.card:ℝ)≤v*(1+(R:ℝ))^8)
    (X : SpinCutMatrix (Site L)) (hX : X.IsHermitian) (hXn : ‖X‖=1)
    (μ : ℝ) (bias : ℝ) :
    let B := spinLightConeBall b x R
    ∀ hBD : B⊆D,
    let m := SpinConfig (SpinOutside D)
    let A := exteriorRegisterReindex (spinRegisterSplit D).symm
    let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=m)
    let Q := regionalCompressedHamiltonian b K g D
    let hQ := regionalCompressedHamiltonian_hermitian b K g D
    let hJ := physicalEmbedding_hermitian J hQ
    let p (i : B×Fin 3) := regionalCompressedPauli D i.1.1 (hBD i.1.2) i.2
    let E := fun η : FaithfulDensityMatrix (SpinConfig D×m)=>gaussianParentForm (J Q) (fun i=>J (p i)) (CFC.sqrt η.matrix)
    (∀ρ τ : FaithfulDensityMatrix (SpinConfig D×m),compressedMomentsMatch D B ρ τ →
      umegakiEntropy ρ (gibbsDensity (J Q) hJ)-umegakiEntropy τ (gibbsDensity (J Q) hJ)≤
      Real.exp (-(R:ℝ))+Real.exp (c₄*(1+(B.card:ℝ)+(R:ℝ))^2)*Real.sqrt (E ρ)) →
    (∀V,∀hV : V.IsHermitian,compressedExterior D B V →
      let γ := gibbsState (J Q+V) (hJ.add hV)
      ‖(A.symm X*γ).trace-(μ:ℂ)‖≤bias) →
    let G := (gaussianHeisenbergLinearMap (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
      (exteriorTFIMRegionalProposal L B)).toContinuousLinearMap
    let P := v*(2*Real.log 2+10*M)
    let S := Real.exp 1*(1+v*((5/2)*Real.log 2+5*M))
    let t := Real.exp (clock*(1+(R:ℝ))^4)
    ‖NormedSpace.exp (t • G) X-(μ:ℂ) • (1:SpinCutMatrix (Site L))‖≤
      (2*S+Real.sqrt (2*(1+Real.sqrt P)))*Real.exp (-(R:ℝ)/2)+bias := by
  intro B hBD m A J Q hQ hJ p E h41 hLPPL G P S t
  let r : ℝ := R
  let u := (1-Real.exp (-(10*r)))*t
  let d := (1+Real.sqrt P)*Real.exp (-r)
  have hr : 1≤r := by unfold r; exact_mod_cast hR
  have hl : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hP : 0≤P := by unfold P; positivity
  have hS : 0≤S := by unfold S; positivity
  have hB : (B.card:ℝ)≤4*(1+r)^2 := by
    have hb : (B.card:ℝ)≤(2*r+1)^2 := by unfold r; exact_mod_cast card_spinLightConeBall_le_square b x R
    exact hb.trans ((pow_le_pow_left₀ (by positivity) (by linarith : 2*r+1≤2*(1+r)) 2).trans_eq (by ring))
  have hclk (e : ℝ) := regional_static_clock_one r (B.card:ℝ) c₄ clock P S e hr
    (by positivity) hc₄ hP hS hB hclock
  obtain ⟨hu,hut,hsm,_⟩ := hclk 0
  change 0<u at hu
  change u<t at hut
  change S*(1+r)^8/u*(t-u)≤2*S*Real.exp (-r) at hsm
  have hcost := exterior_regional_active_clock_cost b K g M hM D
  have hCost : 2*Real.log (Fintype.card (SpinConfig D):ℝ)+2*‖Q‖≤P*(1+r)^8 :=
    hcost.1.trans ((mul_le_mul_of_nonneg_right hSize (by positivity)).trans_eq (by unfold P;ring))
  have hClock : exteriorRegionalIdleClock Q≤S*(1+r)^8 := by
    apply hcost.2.trans
    have h1 : 1≤(1+r)^8 := one_le_pow₀ (by linarith)
    calc _ ≤ Real.exp 1*((1+r)^8+(v*(1+r)^8)*((5/2)*Real.log 2+5*M)) := by gcongr
         _ = _ := by unfold S;ring
  have hWindow : (exteriorRegionalIdleClock Q/u)*(t-u)≤2*S*Real.exp (-r) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hClock hu.le) (sub_nonneg.mpr hut.le)).trans hsm
  have hProj (η : FaithfulDensityMatrix (SpinConfig D×m))
      (he : (t-u)*E η≤2*Real.log (Fintype.card (SpinConfig D):ℝ)+2*‖Q‖) :
      ∃V,∃hV : V.IsHermitian, compressedExterior D B V ∧
      let γ := gibbsDensity (J Q+V) (hJ.add hV)
      umegakiEntropy η (gibbsDensity (J Q) hJ)-umegakiEntropy γ (gibbsDensity (J Q) hJ)≤d ∧
        ((η.matrix-γ.matrix)*V).trace.re=0 := by
    obtain ⟨V,hV,hExt,hm,_⟩ := compressedExterior_information_projection D B η hJ
    exact ⟨V,hV,hExt,(h41 η _ hm).trans ((hclk (E η)).2.2.2 (he.trans hCost)),hm V hV hExt⟩
  let Y := A.symm X
  have hY : Y.IsHermitian := physicalEmbedding_hermitian A.symm.toStarAlgHom hX
  have hn : ‖Y‖=1 := (NonUnitalStarAlgHom.norm_map A.symm A.symm.injective X).trans hXn
  have hp (i : B×Fin 3) : (p i).IsHermitian := regionalCompressedPauli_hermitian D _ _ _
  let q := fun i=>J (p i)
  let hq (i : B×Fin 3) := physicalEmbedding_hermitian J (hp i)
  let H := exteriorRegionalIdleGenerator (a:=m) hQ p
  have hh := exterior_regional_expectation_operator_norm hJ q hq (hu.trans hut).le Y hY μ
    (fun ρ=>by
      have h := exterior_regional_idle_cut_expectation hQ p hp hu hut ρ Y (μ:ℂ) bias d
        (compressedExterior D B) hProj (fun V hV hExt=>by rw [hn,mul_one];exact hLPPL V hV hExt)
      rwa [hn,mul_one] at h)
  have hw : NormedSpace.exp (t • G) X-(μ:ℂ) • 1=
      A (NormedSpace.exp (t • H) Y-(μ:ℂ) • 1) := by
    have h := exterior_regional_plain_cut_evolution b K g B D hBD t Y
    change A (NormedSpace.exp (t • H) Y)=NormedSpace.exp (t • G) (A Y) at h
    rw [map_sub,map_smul,map_one,h]
    simp [Y]
  rw [hw,NonUnitalStarAlgHom.norm_map A A.injective]
  change ‖gaussianRegionalSemigroupCP hJ q hq t (hu.trans hut).le Y-(μ:ℂ) • 1‖≤_
  apply hh.trans
  have hsqrt : Real.sqrt (2*d)=Real.sqrt (2*(1+Real.sqrt P))*Real.exp (-r/2) := by
    rw [show 2*d=(2*(1+Real.sqrt P))*Real.exp (-r) by unfold d;ring,Real.sqrt_mul (by positivity),←Real.exp_half]
  have hExp : Real.exp (-r)≤Real.exp (-r/2) := Real.exp_le_exp.mpr (by linarith)
  rw [hsqrt]
  calc _ ≤ 2*S*Real.exp (-r/2)+Real.sqrt (2*(1+Real.sqrt P))*Real.exp (-r/2)+bias := by
          exact add_le_add (add_le_add (hWindow.trans (mul_le_mul_of_nonneg_left hExp (by positivity))) le_rfl) le_rfl
       _ = _ := by ring

end TFIMCKG
