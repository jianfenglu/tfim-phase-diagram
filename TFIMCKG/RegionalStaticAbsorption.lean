module
public import TFIMCKG.RegionalStaticClock
public import TFIMCKG.CompressedLowEnergyProjection

/-! Appendix A, Lemma 5.8 up to its two named analytic suppliers:
the exact static Theorem 4.1 on the half-ball and the cited entropy-to-
square-root-energy inequality. Everything else, including optimizer
existence, the exponential scales, arbitrary joint tilt, and actual
joint Hilbert-space dimensions, is proved in Lean. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

set_option maxHeartbeats 900000 in
theorem tfimRegional_compressed_absorption_exponential (K g v c₄ clock : ℝ) (hv : 0≤v) (hc₄ : 0≤c₄)
    (hclock : 50*c₄+20≤clock) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) (D : Finset (Site L)),(D.card:ℝ)≤v*(1+(R j:ℝ))^8 →
    let B := spinLightConeBall b x (R k)
    let U := spinLightConeBall b x (R j)
    let W := spinLightConeBall b x (R j/2)
    ∀(hB : B⊆D) (hU : U⊆D) (hW : W⊆D),spinLightConeBall b x (R j/2+1)⊆D →
    let Q := regionalJointHamiltonian b K g D
    let hQ := regionalJointHamiltonian_hermitian b K g D
    let p := regionalJointProposals D B hB
    let q := regionalJointProposals D U hU
    let w := regionalJointProposals D W hW
    let E := fun η : FaithfulDensityMatrix (SpinConfig D×SpinConfig D)=>gaussianParentForm Q w (CFC.sqrt η.matrix)
    (∀η,Real.pi*E η≤gaussianEntropyProduction hQ q η) → compressedStaticFourOne D W hQ E c₄ →
    let Φ := gaussianRegionalSemigroupCP hQ p (regionalJointProposals_hermitian D B hB)
      (Real.exp (clock*(1+(R k:ℝ))^4)) (Real.exp_pos _).le
    let Ψ := gaussianRegionalSemigroupCP hQ q (regionalJointProposals_hermitian D U hU)
      (Real.exp (clock*(1+(R j:ℝ))^4)) (Real.exp_pos _).le
    ∀X,‖Ψ (Φ X)-Ψ X‖≤(C*Real.exp (-c*(R j:ℝ)))*‖X‖ := by
  obtain ⟨c₀,C₀,N,hc₀,hC₀,hN,hh⟩ := tfimRegional_compressed_absorption K g clock
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hl : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  let P := v*(2*Real.log 2+10*M)
  let S := Real.exp 1*(1+v*(Real.log 2+5*M))
  let A := 1+Real.sqrt (P/Real.pi)
  let c := min (1/2:ℝ) c₀
  let C := 2*(2*(2*S+Real.sqrt (2*A))+C₀)
  have hP : 0≤P := by dsimp only [P];positivity
  have hS : 0≤S := by dsimp only [S];positivity
  have hA : 0≤A := by dsimp only [A];positivity
  refine ⟨c,C,N,lt_min (by norm_num) hc₀,by dsimp only [C];positivity,hN,?_⟩
  intro r₀ hr j k hj R L b x D hsize B U W hB hU hW hpad Q hQ p q w E hEP h41 Φ Ψ X
  let t : ℝ := R j
  let T := Real.exp (clock*(1+t)^4)
  let a := (1-Real.exp (-(10*t)))*T
  let d := A*Real.exp (-t)
  have hj₂ : 2≤R j := hN.trans (hr.trans ((regionalExpansionScale_strictMono r₀ (hN.trans hr)).monotone (Nat.zero_le j)))
  have h₁ : 1≤t := by dsimp only [t];exact_mod_cast (by omega : 1≤R j)
  have h₀ : 0≤t := zero_le_one.trans h₁
  have hWsize : (W.card:ℝ)≤4*(1+t)^2 := by
    have h : (W.card:ℝ)≤(2*((R j/2:ℕ):ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x (R j/2)
    have hdiv : ((R j/2:ℕ):ℝ)≤t := by dsimp only [t];exact_mod_cast Nat.div_le_self (R j) 2
    apply h.trans
    have hs := pow_le_pow_left₀ (by positivity : 0≤2*((R j/2:ℕ):ℝ)+1) (by linarith : 2*((R j/2:ℕ):ℝ)+1≤2*(1+t)) 2
    nlinarith only [hs]
  have hsclk (e:ℝ) := regional_static_clock t (W.card:ℝ) c₄ clock P S e h₁ (by positivity) hc₄ hP hS hWsize hclock
  obtain ⟨ha,haT,hsm,_⟩ := hsclk 0
  change 0<a at ha
  change a<T at haT
  change S*(1+t)^8/a*(T-a)≤2*S*Real.exp (-t) at hsm
  have hpCost : (D.card:ℝ)*(2*Real.log 2+10*M)≤P*(1+t)^8 := calc
    _ ≤ (v*(1+t)^8)*(2*Real.log 2+10*M) := by gcongr
    _ = _ := by dsimp only [P];ring
  have hsCost : Real.exp 1*(1+(D.card:ℝ)*(Real.log 2+5*M))≤S*(1+t)^8 := by
    have hp₁ : 1≤(1+t)^8 := one_le_pow₀ (by linarith)
    calc _ ≤ Real.exp 1*((1+t)^8+(v*(1+t)^8)*(Real.log 2+5*M)) := by gcongr
         _ = _ := by dsimp only [S];ring
  have hη : Real.exp (-t)<1/2 := by
    rw [Real.exp_neg,one_div,inv_lt_inv₀ (by positivity) (by norm_num : 0<(2:ℝ))]
    exact (by linarith : (2:ℝ)≤t+1).trans_lt (Real.add_one_lt_exp (x:=t) (by linarith))
  have hproject (η : FaithfulDensityMatrix (SpinConfig D×SpinConfig D)) (he : (T-a)*(Real.pi*E η)≤(D.card:ℝ)*(2*Real.log 2+10*M)) :
      ∃F,∃hF:F.IsHermitian,compressedExterior D W F ∧
      let γ := gibbsDensity (Q+F) (hQ.add hF)
      umegakiEntropy η (gibbsDensity Q hQ)-umegakiEntropy γ (gibbsDensity Q hQ)≤d ∧ ((η.matrix-γ.matrix)*F).trace.re=0 := by
    have hs := compressedProjection_from_four_one D W hQ E c₄ h41 η (Real.exp (-t)) (Real.exp_pos _) hη
    obtain ⟨F,hF,hExt,hg,hm,_⟩ := hs
    have hz : Real.log (1/Real.exp (-t))=t := by rw [one_div,←Real.exp_neg,neg_neg,Real.log_exp]
    rw [hz] at hg
    have hbound := (hsclk (E η)).2.2.2 (he.trans hpCost)
    exact (show ∃F,∃hF:F.IsHermitian,compressedExterior D W F ∧
      let γ := gibbsDensity (Q+F) (hQ.add hF)
      umegakiEntropy η (gibbsDensity Q hQ)-umegakiEntropy γ (gibbsDensity Q hQ)≤d ∧ ((η.matrix-γ.matrix)*F).trace.re=0
      from ⟨F,hF,hExt,hg.trans hbound,hm⟩)
  have hout := (hh r₀ hr j k hj L b x D hB hU hW hpad a ha haT d hEP hproject).2 X
  apply hout.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg X)
  have hsm' : Real.exp 1*(1+(D.card:ℝ)*(Real.log 2+5*M))/a*(T-a)≤2*S*Real.exp (-t) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsCost ha.le) (sub_nonneg.mpr haT.le)).trans hsm
  have hsq : Real.sqrt (2*d)=Real.sqrt (2*A)*Real.exp (-t/2) := by
    rw [show 2*d=(2*A)*Real.exp (-t) by dsimp only [d];ring,Real.sqrt_mul (by positivity),←Real.exp_half]
  have hT1 : Real.exp (-t)≤Real.exp (-c*t) := Real.exp_le_exp.mpr (by
    have hc : c≤1 := (min_le_left ..).trans (by norm_num);nlinarith [mul_le_mul_of_nonneg_right hc h₀])
  have hT2 : Real.exp (-t/2)≤Real.exp (-c*t) := Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) c₀) h₀])
  have hT3 : Real.exp (-c₀*t)≤Real.exp (-c*t) := Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) c₀) h₀])
  change 2*(2*(_/a*(T-a)+Real.sqrt (2*d))+C₀*Real.exp (-c₀*t))≤C*Real.exp (-c*t)
  rw [hsq]
  calc
    _ ≤ 2*(2*((2*S)*Real.exp (-c*t)+Real.sqrt (2*A)*Real.exp (-c*t))+C₀*Real.exp (-c*t)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (hsm'.trans (mul_le_mul_of_nonneg_left hT1 (by positivity)))
          (mul_le_mul_of_nonneg_left hT2 (Real.sqrt_nonneg _))) (by norm_num))
        (mul_le_mul_of_nonneg_left hT3 hC₀)) (by norm_num)
    _ = _ := by dsimp only [C];ring

end TFIMCKG
