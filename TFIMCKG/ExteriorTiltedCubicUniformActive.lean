module
public import TFIMCKG.ExteriorTiltedCubicTransportPath
public import TFIMCKG.ExteriorTiltedCubicLogProfile

/-! The physical per-copy Prop.6.4 source ledger. A single logarithmic
collar is chosen for all finite boxes and arbitrary Hermitian exterior
fields. There is no further static or dynamical assumption here:
the inputs are the exact cubic transport/local-source theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 3000000 in
theorem exterior_tilted_cubic_uniform_active
    (K g k B a CL α TxM cₜ Aₜ : ℝ) (hK : 0≤K) (hg : 0≤g)
    (hk : 0≤k) (hB : 0≤B) (ha : 0<a) (hCL : 0≤CL) (hα : 0<α) (hTxM : 0≤TxM)
    (hcₜ : 0<cₜ) (hAₜ : 0≤Aₜ)
    (m : ℕ) (hm : 0<m) (hmK : 3*K≤(m:ℝ)) (hmg : 3*g≤(m:ℝ))
    (hHeat : ∀u∈Icc (0:ℝ) 1,
      exteriorThermalHeatRate (disorderedManuscriptK K u) (disorderedManuscriptG g u)≤k) :
    ∃ A₀ β₀ P₀ P₁ P₂ β₂ : ℝ,0<A₀ ∧ 0<β₀ ∧ 0≤P₀ ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0<β₂ ∧ 2≤β₀*A₀ ∧
    ∃ Rlim : ℕ,∀R≥Rlim,
    let ℓ := exteriorTiltLogRadius A₀ (R:ℝ)
    let W := 2*(ℓ+1)
    let A := P₀*Real.exp (-β₀*Real.sqrt (Real.sqrt (ℓ:ℝ)))
    let N := P₂*Real.exp (-β₂*Real.sqrt (Real.sqrt (R:ℝ)))
    16*(ℓ+1)≤R ∧
    ∀τ∈Icc (0:ℝ) 1,
    let h := τ/(exteriorTiltSlabCount R W:ℝ)
    let E := P₁*((10*(2*(ℓ+1)+1)^2:ℕ)*((3*max K g)*h))
    ∀ (L : ℕ) (b : Boundary) (i : Site L)
      (U : ℝ→ExteriorLROp (Site L)),
      exteriorLRBothOrientations L b U CL α →
      (∀u∈Icc (0:ℝ) 1,star (U u)*U u=1) →
      (∀q : DisorderedManuscriptSourceLabel L b m,∀u∈Icc (0:ℝ) 1,
        exteriorTiltAtPhysicalLPPL b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
          (disorderedManuscriptSourceAnchor m q) 2 (disorderedManuscriptSource K g m q u) B a) →
      (∀q : DisorderedManuscriptSourceLabel L b m,∀u∈Icc (0:ℝ) 1,
        ‖exteriorTiltCubicTx K g k 2 m q u‖≤TxM) →
      (∀q : DisorderedManuscriptSourceLabel L b m,∀u∈Icc (0:ℝ) 1,
        ‖exteriorTiltCLMComm (exteriorTiltCubicTx K g k 2 m q u)
          (U u*exteriorTiltVacuumComplement i*star (U u))‖≤
          Aₜ*Real.exp (-cₜ*Real.sqrt (Real.sqrt
            ((tfimCutGraph L b).dist i (disorderedManuscriptSourceAnchor m q):ℝ)))) →
      ∀ ρ : ℕ, R≤2*ρ → ρ≤R → ∀ t s : ℝ, t∈Icc (0:ℝ) 1 → s∈Icc (0:ℝ) 1 → s=t+h →
      ∀ F : ExteriorTiltPhysicalField b i (ρ+W),
      let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
      let C := exteriorTiltBoundaryLabels b i ρ ℓ
      let Q := exteriorTiltTrimHamiltonian J
        (exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g)) F.val s
      let hQ u := exterior_tilt_trim_hermitian J
        (exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g)) F.val s u
        F.property.1 (fun j v=>cutTerm_isHermitian (disorderedManuscriptK K v) (disorderedManuscriptG g v) j)
      let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
      let D u := U u*exteriorTiltVacuumComplement i*star (U u)
      ∀u∈Icc t s,∀j∈J,∀q : Fin m,
        ‖D u ((exteriorNormalizedGibbsSource (hQ u) (disorderedManuscriptSource K g m (j,q) u)-
            exteriorTiltCubicTx K g k 2 m (j,q) u) (Ω u))‖≤
          (A+(if j∈C then E else 0))*‖D u (Ω u)‖+N := by
  let M := max K g
  have hM : 0≤M := hK.trans (le_max_left ..)
  obtain ⟨Cₙ,cₙ,hCₙ,hcₙ,hNear⟩ := exterior_tilted_cubic_slab_near_active M hM
  obtain ⟨C_f,c_f,hC_f,hc_f,hFar⟩ := exterior_tilted_cubic_slab_far_active M hM
  let D₀ := max 2 (max ((2*(k+cₙ))/cₙ) ((2*(k+c_f))/c_f))
  have hD : 2≤D₀ := le_max_left ..
  have hD₀ : 0<D₀ := lt_of_lt_of_le (by norm_num) hD
  have hDₙ : 2*(k+cₙ)≤cₙ*D₀ := by
    rw [mul_comm cₙ]
    exact (div_le_iff₀ hcₙ).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hD_f : 2*(k+c_f)≤c_f*D₀ := by
    rw [mul_comm c_f]
    exact (div_le_iff₀ hc_f).mp ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨P_f,β₀,hP_f,hβ₀,hFarCoeff⟩ :=
    exterior_tilt_cubic_clock_coeff_rate M C_f c_f D₀ 2 B a hM hC_f hc_f hD₀ hB ha
  obtain ⟨Pₙ,βₙ,hPₙ,hβₙ,hNearRate⟩ :=
    exterior_tilt_cubic_near_clock_rate M Cₙ cₙ D₀ 2 B a hM hCₙ hcₙ hD₀ hB ha
  let A₀ := 2/β₀
  have hA₀ : 0<A₀ := by unfold A₀; positivity
  have hPay : 2≤β₀*A₀ := by unfold A₀; field_simp; norm_num
  obtain ⟨R₁,hProf⟩ := exterior_tilt_cubic_log_profile A₀ M P_f β₀ hA₀ hM hP_f hβ₀ hPay
  obtain ⟨Pδ,βδ,hPδ,hβδ,R₂,hCent⟩ := exterior_tilted_central_clock_budget M CL α A₀ k D₀ hM hCL hα hk hD₀
  obtain ⟨PΔ,βΔ,hPΔ,hβΔ,hScreen⟩ := exterior_tilt_cubic_screen_rate M CL α hM hCL hα
  let βₜ := cₜ/Real.sqrt (Real.sqrt 4)
  let β₂ := min βₙ (min βδ (min βΔ βₜ))
  have hβ₂ : 0<β₂ := by unfold β₂ βₜ; positivity
  let M₀ := 1+TxM
  let pp := exteriorTiltClockPrefix 2 B a
  have hp : 0≤pp := by
    unfold pp exteriorTiltClockPrefix exteriorThermalSourcePrefactor
    have ha₀ : 0<min a (1/4:ℝ)/2 := by positivity
    exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha₀.le)))
  let P₀ := 2*P_f
  let P₁ := (2*M₀+1)*exteriorTiltReinstatementCost
  let P₂ := Pₙ+(2+M₀)*(2*Pδ*pp)+(3+M₀)*PΔ+Aₜ
  have hCost := exterior_tilt_reinstatement_cost_nonneg
  have hP₁ : 0≤P₁ := by unfold P₁ M₀; positivity
  have hP₂ : 0≤P₂ := by unfold P₂ M₀; positivity
  refine ⟨A₀,β₀,P₀,P₁,P₂,β₂,hA₀,hβ₀,by unfold P₀; positivity,hP₁,hP₂,hβ₂,hPay,
    max 80 (max R₁ R₂),?_⟩
  intro R hR ℓ W A N
  have hR₁ : R₁≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR₂ : R₂≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  obtain ⟨h80,hℓ,hGeo,hTail,hSmall,hv⟩ := hProf R hR₁
  let z := Real.sqrt (Real.sqrt (R:ℝ))
  have hmono (γ : ℝ) (hγ : β₂≤γ) : Real.exp (-γ*z)≤Real.exp (-β₂*z) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hγ (show 0≤z by positivity)])
  have hNearN : exteriorTiltClockSlabCoeff M Cₙ cₙ D₀ 2 B a (R/8)≤N := by
    apply (hNearRate R (by omega)).trans
    apply (mul_le_mul_of_nonneg_left (hmono βₙ (min_le_left ..)) hPₙ).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold P₂
    linarith only [show 0≤(2+M₀)*(2*Pδ*pp) by unfold M₀; positivity,
      show 0≤(3+M₀)*PΔ by unfold M₀; positivity,hAₜ]
  refine ⟨hGeo,?_⟩
  intro τ hτ h E L b i U hLR hUU hLP hTx hComm ρ hρ _ t s ht hs hST F J C Q hQ Ω D u hu j hj q
  have hu01 : u∈Icc (0:ℝ) 1 := ⟨ht.1.trans hu.1,hu.2.trans hs.2⟩
  have hu_s : s-u≤h := by linarith only [hST,hu.1]
  have hh : 0≤h := by
    exact div_nonneg hτ.1 (Nat.cast_nonneg _)
  let x := exteriorTiltPhysicalAnchor j
  let v := (j,q)
  let X := disorderedManuscriptSource K g m v u
  let Tx := exteriorTiltCubicTx K g k 2 m v u
  have hx : x∈cutTermSupport j := (cutTermSupport_nonempty j).choose_spec
  have hXn := disorderedManuscriptSource_norm K g hK hg m hm hmK hmg v u hu01
  have hXh := disorderedManuscriptSource_hermitian K g m v u
  have hXs := disorderedManuscriptSource_support K g m v u
  have hXc := exterior_tilted_manuscript_copy_phys_support K g m v u
  have hKg := exterior_tilt_cubic_path_param_bound K g hK hg u hu01
  have hDNorm := (exterior_tilted_physical_defect_cut b i 1 (by decide) U CL α u hCL hα
    hLR hu01 (hUU u hu01)).2.2.1
  by_cases hn : 2*(tfimCutGraph L b).dist i x≤ρ
  · have h := hNear L b K g i x R ρ ℓ 2 h80 hρ hGeo (by decide) (by omega)
      F.val X F.property.1 hXh F.property.2 hXs hXn u s k D₀ B a hn hk hD hDₙ hB ha
      hKg (hHeat u hu01) (hLP v u hu01) (D u) hDNorm
    apply (h.trans hNearN).trans
    have haf : 0≤A+(if j∈C then E else 0) := by
      have hEA : 0≤E := by unfold E; positivity
      have hA : 0≤A := by unfold A P₀; positivity
      split <;> positivity
    linarith only [mul_nonneg haf (norm_nonneg (D u (Ω u)))]
  · let ε := exteriorTiltClockSlabCoeff M C_f c_f D₀ 2 B a ℓ
    let δ := Pδ*Real.exp (-βδ*z)
    let η := Aₜ*Real.exp (-βₜ*z)
    let O₀ := (exteriorLRPairedMap (Site L)).symm
      (exteriorLRPairedTwirl (spinLightConeBall b i (R/40)) (D u))
    let d := CL*Real.exp (-α*Real.sqrt (Real.sqrt ((R/40:ℕ):ℝ)))
    let Δ := exteriorTiltActualCentralScreen b i (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      d (R/40) (R/8) O₀
    let Er := exteriorTiltRemovedMatrix (disorderedManuscriptK K) (disorderedManuscriptG g) i ρ ℓ j s u
    let V := (10*(2*(ℓ+1)+1)^2:ℕ)*((3*M)*h)
    obtain ⟨hV,hV₁,hV₂⟩ := hv τ hτ
    have hEr := exterior_tilt_removed_cubic_budget K g hK hg i ρ ℓ j hj u s h hh hu01.1 hu.2 hs.2 hu_s
    change ‖Er‖≤(if j∈C then V else 0) at hEr
    have hEr' : ‖Er‖≤V := by
      by_cases hjc : j∈C
      · simpa only [hjc,ite_true] using hEr
      · exact (by simpa only [hjc,ite_false] using hEr : ‖Er‖≤0).trans hV
    have h40 : 0<R/40 := by omega
    have hO₀ := (exterior_tilted_physical_defect_cut b i (R/40) h40 U CL α u hCL hα
      hLR hu01 (hUU u hu01)).2.2.2.2
    have hClock := hCent R hR₂ L b i (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      d ‖O₀‖ hKg (by unfold d; positivity) le_rfl (norm_nonneg _) hO₀
    have hΔ := hScreen R L h80 b i (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      d O₀ hKg (by unfold d; positivity) le_rfl hO₀
    have hη : ‖exteriorTiltCLMComm (D u) Tx‖≤η := by
      have heq : ‖exteriorTiltCLMComm (D u) Tx‖=‖exteriorTiltCLMComm Tx (D u)‖ :=
        norm_sub_rev _ _
      rw [heq]
      apply (hComm v u hu01).trans
      apply mul_le_mul_of_nonneg_left _ hAₜ
      apply Real.exp_le_exp.mpr
      have hd : (R:ℝ)/4≤((tfimCutGraph L b).dist i x:ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
        exact_mod_cast (show R≤((tfimCutGraph L b).dist i x)*4 by omega)
      have hy := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hd)
      rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _)] at hy
      have hp := mul_le_mul_of_nonneg_left hy hcₜ.le
      change -cₜ*Real.sqrt (Real.sqrt ((tfimCutGraph L b).dist i x:ℝ))≤-βₜ*z
      unfold βₜ z
      linarith only [hp,show -(cₜ/Real.sqrt (Real.sqrt 4))*Real.sqrt (Real.sqrt (R:ℝ))=
        -(cₜ*(Real.sqrt (Real.sqrt (R:ℝ))/Real.sqrt (Real.sqrt 4))) by ring]
    have hε := (hFarCoeff ℓ (by omega)).2
    have hResult := hFar L b K g hK hg i x R ρ ℓ 2 h80 hρ hGeo (by decide) hℓ j hx hj
      F.val X F.property.1 hXh F.property.2 hXc hXs hXn u s h k D₀ B a hh hu01 hu.2 hs.2 hu_s
      (lt_of_not_ge hn) hk hD hD_f hB ha U CL α hCL hα hLR (hUU u hu01)
      hKg (hHeat u hu01) (hLP v u hu01) (hε.trans hSmall) (hEr'.trans hV₁)
      ((mul_le_mul_of_nonneg_left hEr' exterior_tilt_reinstatement_cost_nonneg).trans hV₂)
      δ η TxM (by unfold δ; positivity) (by unfold η; positivity) hTxM hClock (hTx v u hu01) hη
    apply hResult.trans
    have hRest : (2*M₀+1)*(exteriorTiltReinstatementCost*‖Er‖) ≤ (if j∈C then E else 0) := by
      by_cases hjc : j∈C
      · rw [if_pos hjc]
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEr' hCost)
          (show 0≤2*M₀+1 by unfold M₀; positivity)
        exact hh.trans_eq (by unfold E P₁ V M; ring)
      · have he : ‖Er‖≤0 := by simpa only [hjc,ite_false] using hEr
        simp only [hjc,ite_false]
        exact mul_nonpos_of_nonneg_of_nonpos (by unfold M₀; positivity)
          (mul_nonpos_of_nonneg_of_nonpos exterior_tilt_reinstatement_cost_nonneg he)
    have hAdd : (2+M₀)*(2*δ*pp)+(3+M₀)*Δ+η≤N := by
      have hδ' : δ≤Pδ*Real.exp (-β₂*z) :=
        mul_le_mul_of_nonneg_left (hmono βδ ((min_le_right _ _).trans (min_le_left _ _))) hPδ
      have hΔ' : Δ≤PΔ*Real.exp (-β₂*z) := hΔ.trans
        (mul_le_mul_of_nonneg_left (hmono βΔ ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) hPΔ)
      have hη' : η≤Aₜ*Real.exp (-β₂*z) :=
        mul_le_mul_of_nonneg_left (hmono βₜ ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))) hAₜ
      calc
        _ ≤ (2+M₀)*(2*(Pδ*Real.exp (-β₂*z))*pp)+(3+M₀)*(PΔ*Real.exp (-β₂*z))+
            Aₜ*Real.exp (-β₂*z) := by gcongr
        _ ≤ P₂*Real.exp (-β₂*z) := by
          unfold P₂
          nlinarith only [mul_nonneg hPₙ (Real.exp_pos (-β₂*z)).le]
    have hMult := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hε (by norm_num : (0:ℝ)≤2)) hRest)
      (norm_nonneg (D u (Ω u)))
    change (2*ε+(2*M₀+1)*(exteriorTiltReinstatementCost*‖Er‖))*‖D u (Ω u)‖+
      (2+M₀)*(2*δ*pp)+(3+M₀)*Δ+η ≤ _
    linarith only [hMult,hAdd]

end TFIMCKG
