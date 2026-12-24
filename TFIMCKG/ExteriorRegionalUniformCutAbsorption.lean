module
public import TFIMCKG.ExteriorRegionalIdleAbsorption
public import TFIMCKG.ExteriorRegionalProposalRestriction
public import TFIMCKG.ExteriorRegionalUniformCompressedReturn
public import TFIMCKG.ExteriorRegionalClockBudgetOne
public import TFIMCKG.CompressedInformationProjection

/-! Fixed physical cut selected-accuracy absorption, uniform both in
the actual path parameters and all finite idle reference registers. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix.Norms.L2Operator Matrix MatrixOrder ComplexOrder
universe uIdle

theorem exterior_regional_active_clock_cost {L : ℕ} (b : Boundary) (K g M : ℝ)
    (hM : max |K| |g|≤M) (D : Finset (Site L)) :
    let Q := regionalCompressedHamiltonian b K g D
    2*Real.log (Fintype.card (SpinConfig D):ℝ)+2*‖Q‖≤(D.card:ℝ)*(2*Real.log 2+10*M) ∧
    exteriorRegionalIdleClock Q≤Real.exp 1*(1+(D.card:ℝ)*((5/2)*Real.log 2+5*M)) := by
  intro Q
  have hlog : Real.log (Fintype.card (SpinConfig D):ℝ)=(D.card:ℝ)*Real.log 2 := by
    simp only [SpinConfig,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_pow]
  have hnorm : ‖Q‖≤5*(D.card:ℝ)*M := (regionalCompressedHamiltonian_norm_le b K g D).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))
  constructor
  · rw [hlog]; linarith only [hnorm]
  · rw [exteriorRegionalIdleClock,hlog]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hnorm]

set_option maxHeartbeats 1250000 in
theorem exterior_regional_uniform_cut_absorption (M v c₄ clock : ℝ) (hM : 0≤M) (hv : 0≤v)
    (hc₄ : 0≤c₄) (hclock : 50*c₄+20≤clock) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧
    ∀(K g : ℝ),max |K| |g|≤M → ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) (D : Finset (Site L)),(D.card:ℝ)≤v*(1+(R j:ℝ))^8 →
    let B := spinLightConeBall b x (R k)
    let U := spinLightConeBall b x (R j)
    let W := spinLightConeBall b x (R j/2)
    ∀(hB : B⊆D) (hU : U⊆D),spinLightConeBall b x (R j/2+1)⊆D →
    ∀{a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a],
    let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=a)
    let Q := regionalCompressedHamiltonian b K g D
    let hQ := regionalCompressedHamiltonian_hermitian b K g D
    let hJ := physicalEmbedding_hermitian J hQ
    let p (i : B×Fin 3) := regionalCompressedPauli D i.1.1 (hB i.1.2) i.2
    let q (i : U×Fin 3) := regionalCompressedPauli D i.1.1 (hU i.1.2) i.2
    let w (i : W×Fin 3) := regionalCompressedPauli D i.1.1
      (hU (regional_ball_mono b x (Nat.div_le_self (R j) 2) i.1.2)) i.2
    let E := fun η : FaithfulDensityMatrix (SpinConfig D×a)=>gaussianParentForm (J Q) (fun i=>J (w i)) (CFC.sqrt η.matrix)
    (∀ρ τ : FaithfulDensityMatrix (SpinConfig D×a),compressedMomentsMatch D W ρ τ →
      umegakiEntropy ρ (gibbsDensity (J Q) hJ)-umegakiEntropy τ (gibbsDensity (J Q) hJ)≤
      Real.exp (-(R j:ℝ)) +
        Real.exp (c₄*(1+(W.card:ℝ)+(R j:ℝ))^2)*Real.sqrt (E ρ)) →
    let F := NormedSpace.exp (Real.exp (clock*(1+(R k:ℝ))^4) • exteriorRegionalIdleGenerator (a:=a) hQ p)
    let G := NormedSpace.exp (Real.exp (clock*(1+(R j:ℝ))^4) • exteriorRegionalIdleGenerator (a:=a) hQ q)
    ‖G*F-G‖≤C*Real.exp (-c*(R j:ℝ)) := by
  obtain ⟨c₀,C₀,N,hc₀,hC₀,hN,hh⟩ := exterior_regional_uniform_compressed_nested_tilt_return.{uIdle} M clock hM
  let P := v*(2*Real.log 2+10*M)
  let S := Real.exp 1*(1+v*((5/2)*Real.log 2+5*M))
  let A := 1+Real.sqrt P
  let c := min (1/2:ℝ) c₀
  let C := 2*(2*(2*S+Real.sqrt (2*A))+C₀)
  have hl : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hP : 0≤P := by dsimp only [P];positivity
  have hS : 0≤S := by dsimp only [S];positivity
  have hA : 0≤A := by dsimp only [A];positivity
  refine ⟨c,C,N,lt_min (by norm_num) hc₀,by dsimp only [C];positivity,hN,?_⟩
  intro K g hKg r₀ hr j k hj R L b x D hSize B U W hB hU hpad a _ _ _ J Q hQ hJ p q w E h41 F G
  let r : ℝ := R j
  let hWU : W⊆U := regional_ball_mono b x (Nat.div_le_self (R j) 2)
  let t := Real.exp (clock*(1+r)^4)
  let u := (1-Real.exp (-(10*r)))*t
  let t₀ := Real.exp (clock*(1+(R k:ℝ))^4)
  let d := A*Real.exp (-r)
  have hp (i : B×Fin 3) : (p i).IsHermitian := regionalCompressedPauli_hermitian D _ _ _
  have hq (i : U×Fin 3) : (q i).IsHermitian := regionalCompressedPauli_hermitian D _ _ _
  have hj₂ : 2≤R j := hN.trans (hr.trans ((regionalExpansionScale_strictMono r₀ (hN.trans hr)).monotone (Nat.zero_le j)))
  have h₁ : 1≤r := by unfold r; exact_mod_cast (by omega : 1≤R j)
  have h₀ : 0≤r := zero_le_one.trans h₁
  have hWsize : (W.card:ℝ)≤4*(1+r)^2 := by
    have h : (W.card:ℝ)≤(2*((R j/2:ℕ):ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x (R j/2)
    have hdiv : ((R j/2:ℕ):ℝ)≤r := by unfold r;exact_mod_cast Nat.div_le_self (R j) 2
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by linarith : 2*((R j/2:ℕ):ℝ)+1≤2*(1+r)) 2).trans_eq (by ring))
  have hclk (e:ℝ) := regional_static_clock_one r (W.card:ℝ) c₄ clock P S e h₁ (by positivity)
    hc₄ hP hS hWsize hclock
  obtain ⟨hu,hut,hsm,_⟩ := hclk 0
  change 0<u at hu
  change u<t at hut
  change (S*(1+r)^8/u)*(t-u)≤2*S*Real.exp (-r) at hsm
  obtain ⟨hcost,hclockcost⟩ := exterior_regional_active_clock_cost b K g M hKg D
  have hCost : 2*Real.log (Fintype.card (SpinConfig D):ℝ)+2*‖Q‖≤P*(1+r)^8 :=
    hcost.trans ((mul_le_mul_of_nonneg_right hSize (by positivity)).trans_eq (by unfold P;ring))
  have hClock : exteriorRegionalIdleClock Q≤S*(1+r)^8 := by
    apply hclockcost.trans
    have h1 : 1≤(1+r)^8 := one_le_pow₀ (by linarith)
    calc _ ≤ Real.exp 1*((1+r)^8+(v*(1+r)^8)*((5/2)*Real.log 2+5*M)) := by gcongr
         _ = _ := by unfold S;ring
  have hProj (η : FaithfulDensityMatrix (SpinConfig D×a))
      (he : (t-u)*E η≤2*Real.log (Fintype.card (SpinConfig D):ℝ)+2*‖Q‖) :
      ∃V,∃hV : V.IsHermitian, compressedExterior D W V ∧
      let γ := gibbsDensity (J Q+V) (hJ.add hV)
      umegakiEntropy η (gibbsDensity (J Q) hJ)-umegakiEntropy γ (gibbsDensity (J Q) hJ)≤d ∧
        ((η.matrix-γ.matrix)*V).trace.re=0 := by
    obtain ⟨V,hV,hExt,hm,_⟩ := compressedExterior_information_projection D W η hJ
    refine ⟨V,hV,hExt,(h41 η _ hm).trans ?_,hm V hV hExt⟩
    exact (hclk (E η)).2.2.2 (he.trans hCost)
  have hOut := exterior_regional_idle_absorption hQ p q hp hq
    (u:=t₀) (l:=u) (t:=t) (Real.exp_pos _).le hu hut E (compressedExterior D W) d (C₀*Real.exp (-c₀*r))
    (by positivity) (exterior_regional_compressed_production_restrict b K g D U W hU hWU)
    hProj (hh K g hKg r₀ hr j k hj L b x D hB hpad)
  have hsm' : (exteriorRegionalIdleClock Q/u)*(t-u)≤2*S*Real.exp (-r) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hClock hu.le) (sub_nonneg.mpr hut.le)).trans hsm
  have hsqrt : Real.sqrt (2*d)=Real.sqrt (2*A)*Real.exp (-r/2) := by
    rw [show 2*d=(2*A)*Real.exp (-r) by unfold d;ring,Real.sqrt_mul (by positivity),←Real.exp_half]
  have hc : c≤1/2 := min_le_left ..
  have h₁e : Real.exp (-r)≤Real.exp (-c*r) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc h₀,h₀])
  have h₂e : Real.exp (-r/2)≤Real.exp (-c*r) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc h₀])
  have h₃e : Real.exp (-c₀*r)≤Real.exp (-c*r) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) c₀) h₀])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  have hh' := hOut.2 X
  change ‖(G*F-G) X‖≤2*(2*((exteriorRegionalIdleClock Q/u)*(t-u)+Real.sqrt (2*d))+C₀*Real.exp (-c₀*r))*‖X‖ at hh'
  apply hh'.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg X)
  rw [hsqrt]
  calc
    _ ≤ 2*(2*((2*S)*Real.exp (-c*r)+Real.sqrt (2*A)*Real.exp (-c*r))+C₀*Real.exp (-c*r)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (hsm'.trans (mul_le_mul_of_nonneg_left h₁e (by positivity)))
          (mul_le_mul_of_nonneg_left h₂e (Real.sqrt_nonneg _))) (by norm_num))
        (mul_le_mul_of_nonneg_left h₃e hC₀)) (by norm_num)
    _ = _ := by unfold C;ring

end TFIMCKG
