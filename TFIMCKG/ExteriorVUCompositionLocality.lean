module
public import TFIMCKG.EntropyFlowPolynomialLRBoth
public import TFIMCKG.ExteriorTiltedGapTensorAbsorption

/-! Compose the polynomial V cone with the stretched U cone at separate
half radii. The second cone pays the cardinality of the first actual
support. This is a single-operator estimate, used only on the onsite
number projections, not a componentwise estimate for Kraus columns. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

theorem exterior_vu_unitary_opNorm_le (U : ExteriorLROp (Site L)) (hU : star U*U=1) :
    ‖U‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [exterior_tilt_norm_of_unitary_apply U v hU,one_mul]

theorem exterior_vu_conjugation_norm_le (U Z : ExteriorLROp (Site L)) (hU : star U*U=1) :
    ‖star U*Z*U‖≤‖Z‖ := by
  have hn := exterior_vu_unitary_opNorm_le U hU
  have hs : ‖star U‖≤1 := (norm_star U).trans_le hn
  exact (norm_mul_le ..).trans <| (mul_le_of_le_one_right (norm_nonneg _) hn).trans <|
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hs)

theorem exterior_vu_nested_neighborhood (b : Boundary) (i : Site L) (p q : ℕ) :
    (exteriorLRSpinNeighborhood b (spinLightConeBall b i p) q:Set (Site L)) ⊆
      spinLightConeBall b i (p+q) := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
  have hix := (mem_spinLightConeBall_iff_dist b i x p).mp hx
  have hxy := (mem_spinLightConeBall_iff_dist b x y q).mp hy
  have ht := (tfimCutGraph_reachable b i x).dist_triangle_left y
  exact (mem_spinLightConeBall_iff_dist b i y (p+q)).mpr (by omega)

private theorem vu_half_radius_power (l : ℕ) :
    1+(l:ℝ)≤2*(1+((l/2:ℕ):ℝ)) := by
  have hh : 1+l≤2*(1+l/2) := by omega
  exact_mod_cast hh

set_option maxHeartbeats 900000 in
theorem exterior_vu_locality_composition (CU CV a : ℝ)
    (hCU : 0≤CU) (hCV : 0≤CV) (ha : 0<a) :
    ∃ ε : ℝ,0≤ε ∧ ∀ (L : ℕ) (b : Boundary)
      (U V : ℝ→ExteriorLROp (Site L)),
      exteriorLRBothOrientations L b U CU a →
      entropyFlowLRBothPolynomial L b V CV →
      ∀ t∈Icc (0:ℝ) 1,star (U t)*U t=1 → V t*star (V t)=1 →
      ∀ (i : Site L) (l : ℕ) (Z : ExteriorLROp (Site L)),exteriorDoubledLocalCLM ({i}:Set (Site L)) Z →
        ‖Z‖≤1 →
      let A := star (U t)*(V t*Z*star (V t))*U t
      ∃ B,exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) B ∧
        ‖A-B‖≤ε/(1+(l:ℝ))^4 := by
  obtain ⟨C,hC,hPower⟩ := transport_stretched_to_power a (1/4) ha (by norm_num) 6
  let E := CV+4*CU*C*(1+CV)
  have hE : 0≤E := by unfold E; positivity
  let ε := 16*(1+E)
  refine ⟨ε,by unfold ε;positivity,?_⟩
  intro L b U V hU hV t ht hUU hVV i l Z hZ hZn A
  have hVrev : star (star (V t))*star (V t)=1 := by simpa only [star_star] using hVV
  let D := V t*Z*star (V t)
  have hDn : ‖D‖≤1 := by
    change ‖V t*Z*star (V t)‖≤1
    simpa only [star_star] using (exterior_vu_conjugation_norm_le (star (V t)) Z hVrev).trans hZn
  have hAn : ‖A‖≤1 := (exterior_vu_conjugation_norm_le (U t) D hUU).trans hDn
  by_cases hl : l<2
  · have hI := exterior_doubled_local_clm_one (spinLightConeBall b i l:Set (Site L))
    have h0 : exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) (0:ExteriorLROp (Site L)) := by
      simpa only [sub_self] using exterior_doubled_local_clm_sub hI hI
    refine ⟨0,h0,?_⟩
    rw [sub_zero]
    have hr : (l:ℝ)≤1 := by exact_mod_cast (show l≤1 by omega)
    have hp : (1+(l:ℝ))^4≤16 := by
      have := pow_le_pow_left₀ (by positivity : 0≤1+(l:ℝ)) (by linarith : 1+(l:ℝ)≤2) 4
      norm_num at this
      exact this
    exact hAn.trans ((le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; unfold ε;linarith only [hp,hE]))
  let s := l/2
  have hs : 0<s := by unfold s;omega
  let S := spinLightConeBall b i s
  let D₀ := exteriorLRPairedTwirl S D
  have hS : exteriorLRSpinNeighborhood b ({i}:Finset (Site L)) s=S := by
    simp [exteriorLRSpinNeighborhood,S]
  have hD₀ : exteriorDoubledLocalCLM (S:Set (Site L)) D₀ ∧
      ‖D-D₀‖≤CV*‖Z‖*entropyFlowLRWeight 8 (s:ℝ) := by
    have hh := hV ({i}:Finset (Site L)) s hs Z (by simpa only [Finset.coe_singleton] using hZ) t ht true
    simpa only [hS,ite_true,Finset.card_singleton,Nat.cast_one,mul_one,D₀,D] using hh
  let p : ℝ := 1+(s:ℝ)
  have hp : 1≤p := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hW : entropyFlowLRWeight 8 (s:ℝ)≤1 := by
    unfold entropyFlowLRWeight
    exact div_le_self zero_le_one (one_le_pow₀ hp)
  have hD₁ : ‖D-D₀‖≤CV/p^4 := by
    have hh := (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCV hZn)
      (entropyFlowLRWeight_nonneg 8 (s:ℝ) (Nat.cast_nonneg s)))
    apply hD₀.2.trans (hh.trans _)
    have hf := entropyFlowLRWeight_exponent 4 8 (s:ℝ) (Nat.cast_nonneg _) (by decide)
    simpa only [entropyFlowLRWeight,mul_one_div,p] using mul_le_mul_of_nonneg_left hf hCV
  have hD₂ : ‖D₀‖≤1+CV := by
    have hSmall : ‖D-D₀‖≤CV :=
      hD₀.2.trans <| (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCV hZn)
        (entropyFlowLRWeight_nonneg 8 (s:ℝ) (Nat.cast_nonneg s))).trans (mul_le_of_le_one_right hCV hW)
    calc
      _ = ‖D-(D-D₀)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖D‖+‖D-D₀‖ := norm_sub_le ..
      _ ≤ _ := add_le_add hDn hSmall
  let Y := exteriorLRSpinNeighborhood b S s
  let B := exteriorLRPairedTwirl Y (star (U t)*D₀*U t)
  have hB : exteriorDoubledLocalCLM (Y:Set (Site L)) B ∧
      ‖star (U t)*D₀*U t-B‖≤CU*(S.card:ℝ)*‖D₀‖*Real.exp (-a*Real.sqrt (Real.sqrt (s:ℝ))) := by
    simpa only [Bool.false_eq_true,ite_false,Y,B] using hU S s hs D₀ hD₀.1 t ht false
  have hYs : (Y:Set (Site L))⊆spinLightConeBall b i l := by
    apply (exterior_vu_nested_neighborhood b i s s).trans
    intro z hz
    have hss : s+s≤l := by dsimp only [s]; omega
    exact (mem_spinLightConeBall_iff_dist b i z l).mpr
      (((mem_spinLightConeBall_iff_dist b i z (s+s)).mp hz).trans_le hss)
  have hSsize : (S.card:ℝ)≤4*p^2 := by
    have hh : (S.card:ℝ)≤(2*(s:ℝ)+1)^2 := by exact_mod_cast (card_spinLightConeBall_le_square b i s)
    exact hh.trans ((pow_le_pow_left₀ (by positivity) (show 2*(s:ℝ)+1≤2*p by unfold p;linarith) 2).trans_eq (by ring))
  have hRoot : Real.sqrt (Real.sqrt (s:ℝ))=(s:ℝ)^(1/4:ℝ) := by
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) s)]
    norm_num
  have hB' : ‖star (U t)*D₀*U t-B‖≤(4*CU*C*(1+CV))/p^4 := by
    apply hB.2.trans
    rw [hRoot]
    calc _ ≤ CU*(4*p^2)*(1+CV)*(C/p^6) := by gcongr <;> exact hPower s
         _ = _ := by field_simp [ne_of_gt (zero_lt_one.trans_le hp)] <;> ring
  have hAB : ‖A-B‖≤E/p^4 := by
    let T := star (U t)*D₀*U t
    have hAB' : A-B=(A-T)+(T-B) := by abel
    have hAT : A-T=star (U t)*(D-D₀)*U t := by change star (U t)*D*U t-star (U t)*D₀*U t=_; rw [mul_sub,sub_mul]
    rw [hAB']
    have he := ((exterior_vu_conjugation_norm_le (U t) (D-D₀) hUU).trans hD₁)
    have ht' := (add_le_add he hB').trans_eq (show CV/p^4+(4*CU*C*(1+CV))/p^4=E/p^4 by unfold E;ring)
    exact (norm_add_le ..).trans (by rw [hAT]; exact ht')
  refine ⟨B,exterior_lr_doubled_support_mono hYs hB.1,hAB.trans ?_⟩
  have hp' : 0<p := zero_lt_one.trans_le hp
  have hP := pow_le_pow_left₀ (show 0≤1+(l:ℝ) by positivity) (vu_half_radius_power l) 4
  have hh := mul_le_mul_of_nonneg_left hP hE
  rw [mul_pow] at hh
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold ε
  nlinarith only [hh,pow_nonneg hp'.le 4]

end TFIMCKG
