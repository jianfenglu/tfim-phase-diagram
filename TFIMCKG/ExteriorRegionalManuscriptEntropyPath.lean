module
public import TFIMCKG.ExteriorRegionalManuscriptEntropyInputs
public import TFIMCKG.EntropyFlowActualPathDerivative
public import TFIMCKG.ExteriorTiltedPhysicalGapNumber
public import TFIMCKG.ExteriorTiltedStepGronwall
import all TFIMCKG.EntropyFlowActualPathDerivative

/-! Strict-disordered square-root entropy on the actual V trajectory,
retaining the product initialization and the true endpoint transported
number. The only imported entropy inequalities are the scalar-form
Gross product and rank-free C–D–L C.3 contracts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 950000 in
theorem exterior_regional_manuscript_entropy_path {K g C ξ c Cp : ℝ}
    (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ) (hc : 0≤c) (hCp : 0≤Cp)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ D U : ℝ,0≤D ∧ 0≤U ∧ ∀ (L : ℕ) (b : Boundary),
      let Q s := hamiltonian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let q s := hamiltonian_isHermitian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let Ω s := gibbsSqrt (Q s) (q s)
      ∃ V : ℝ→EntropyFlowSpinOp L,V 0=1 ∧ entropyFlowLRBothPolynomial L b V U ∧
      ∀s∈Icc (0:ℝ) 1,star (V s)*V s=1 ∧ V s*star (V s)=1 ∧
        V s (gaussianVectorizeEquiv _ (Ω 0))=gaussianVectorizeEquiv _ (Ω s) ∧
      ∀ Y : SpinCutMatrix (Site L),Y.IsHermitian → ‖gaussianVectorizeEquiv _ Y‖=1 →
        squaredTransportEntropy Y (Ω s)≤D*
          (∑i : Site L,‖exteriorTiltVacuumComplement i (star (V s) (gaussianVectorizeEquiv _ Y))‖^2) := by
  obtain ⟨m,r₀,hm,hr,A,U,hA,hU,Z₁,Z₂,hZ₁,hZ₂,hZ,hP⟩ :=
    exterior_regional_manuscript_entropy_inputs hK hg hC hξ hBG hDSS
  obtain ⟨C₁,hC₁,hDerivative⟩ :=
    entropyFlow_actual_path_anchored_entropy Z₁ Z₂ hZ₁ hZ₂ hZ c Cp hc hCDL hProd
  let D := (5*(m:ℝ))*C₁*(1+max 1 U)^2
  have hD : 0≤D := by unfold D; positivity
  refine ⟨Cp+D,U,add_nonneg hCp hD,hU,?_⟩
  intro L b Q q Ω
  obtain ⟨hSum,hHC,V,hV₀,hV,hVL⟩ := hP L b
  refine ⟨V,hV₀,hVL,?_⟩
  intro s hs
  refine ⟨(hV s hs).2.1,(hV s hs).2.2.1,(hV s hs).2.2.2,?_⟩
  intro Y hY hYn'
  let Kp := disorderedManuscriptK K
  let gp := disorderedManuscriptG g
  let i := disorderedManuscriptSourceAnchor (N:=L) (b:=b) m
  let X := disorderedManuscriptSource (N:=L) (b:=b) K g m
  have hK₀ : Kp 0=0 := by norm_num [Kp,disorderedManuscriptK,disorderedCubicPositive]
  have hg₀ : gp 0=0 := by norm_num [gp,disorderedManuscriptG,disorderedCubicPositive,disorderedCubic]
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  let J := entropyFlowHilbertStar (SpinConfig (Site L))
  let G t := entropyFlowTFIMExactGenerator L b (Kp t) (gp t) A i r₀ (fun x=>X x t)
  let Y₀ := v.symm (star (V s) (v Y))
  have hX (t : ℝ) (_ : t∈Icc (0:ℝ) 1) (x) : (X x t).IsHermitian :=
    disorderedManuscriptSource_hermitian K g m x t
  have hSkew t ht : star (G t)=-G t :=
    entropyFlow_exactGenerator_isSkew L b (Kp t) (gp t) A i r₀ (fun x=>X x t) (hX t ht)
  have hComm t ht z : J (G t z)=G t (J z) :=
    entropyFlow_exactGenerator_commutes_star L b (Kp t) (gp t) A i r₀ (fun x=>X x t)
      (hX t ht) (hSum t ht) z
  have huv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : star (V t)*V t=1 ∧ V t*star (V t)=1 :=
    ⟨(hV t ht).2.1,(hV t ht).2.2.1⟩
  have hev : v Y₀=star (V s) (v Y) := v.apply_symm_apply _
  have hY₀ : Y₀.IsHermitian := by
    have hz := (entropyFlow_commutes_real_map_both J G V hV₀
      (fun t ht=>(hV t ht).1) huv hSkew hComm s hs (v Y)).2
    rw [show J (v Y)=v Y by rw [entropyFlowHilbertStar_apply,hY.eq],←hev,
      entropyFlowHilbertStar_apply] at hz
    exact v.injective hz
  have hYn : ‖v Y₀‖=1 := by
    rw [hev,exterior_tilt_norm_of_unitary_apply]
    · exact hYn'
    · simpa only [star_star] using (huv s hs).2
  have hback : v.symm (V s (v Y₀))=Y := by
    rw [hev]
    have hv : V s (star (V s) (v Y))=v Y :=
      congrArg (fun (Z : EntropyFlowSpinOp L)=>Z (v Y)) (huv s hs).2
    rw [hv,v.symm_apply_apply]
  have hNum : excitationTransportedNumber (entropyFlowProductFrame L) Y₀ =
      ∑i : Site L,‖exteriorTiltVacuumComplement i (star (V s) (v Y))‖^2 := by
    unfold excitationTransportedNumber
    rw [hev]
    exact (exterior_tilt_number_mass_exact L (star (V s) (v Y))).symm
  have h := hDerivative L b Kp gp A U V hU hVL i (5*m) r₀ X
    (disorderedManuscriptSource_siteCount m) hX
    hK₀ hg₀ hV₀ hSum (fun t ht=>⟨(hV t ht).1,huv t ht,(hV t ht).2.2.2⟩)
    (fun t ht j x u=>(hHC t ht j x u 0).1) (fun t ht j x v=>(hHC t ht j x 0 v).2)
    Y₀ hY₀ hYn s hs
  have hN : 0≤excitationTransportedNumber (entropyFlowProductFrame L) Y₀ :=
    Finset.sum_nonneg (fun _ _=>by positivity)
  have hsD : s*D≤D := mul_le_of_le_one_left hD hs.2
  have h' : squaredTransportEntropy (v.symm (V s (v Y₀))) (Ω s)≤
      (Cp+s*D)*excitationTransportedNumber (entropyFlowProductFrame L) Y₀ := by
    simpa only [D,Nat.cast_mul,Nat.cast_ofNat] using h
  have hf := h'.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsD) hN)
  rw [hback,hNum] at hf
  exact hf

end TFIMCKG
