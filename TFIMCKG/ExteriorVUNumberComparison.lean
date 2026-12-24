module
public import TFIMCKG.ExteriorVUCompositionLocality
public import TFIMCKG.EntropyFlowProductTesters

/-! Native product-number bridge between the two distinct transports.
Only their common Gibbs vector and their two verified localization bounds
are used. There is no comparison of the underlying U and V generators. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

/-- Quadratic form of W N₀ W†, represented by the actual onsite vacuum
complement projections, not a log-density or a variance surrogate. -/
def exteriorVUProductNumber (W : ExteriorLROp (Site L))
    (Y : ExteriorSpinHilbert (Site L)) : ℝ :=
  ∑ i : Site L,‖exteriorTiltVacuumComplement i (star W Y)‖^2

theorem exterior_vu_product_number_nonneg (W : ExteriorLROp (Site L))
    (Y : ExteriorSpinHilbert (Site L)) : 0≤exteriorVUProductNumber W Y :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem exterior_vu_product_number_on_transport
    (W : ExteriorLROp (Site L)) (hW : star W*W=1) (Y : ExteriorSpinHilbert (Site L)) :
    exteriorVUProductNumber W (W Y)=exteriorVUProductNumber (1:ExteriorLROp (Site L)) Y := by
  have hWY : star W (W Y)=Y := congrFun (congrArg DFunLike.coe hW) Y
  simp only [exteriorVUProductNumber,hWY,star_one,one_apply_eq_self]

set_option maxHeartbeats 900000 in
theorem exterior_vu_product_number_compare (CU CV a : ℝ)
    (hCU : 0≤CU) (hCV : 0≤CV) (ha : 0<a) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℕ) (b : Boundary)
      (U V : ℝ→ExteriorLROp (Site L)),
      exteriorLRBothOrientations L b U CU a →
      entropyFlowLRBothPolynomial L b V CV →
      ∀ t∈Icc (0:ℝ) 1,
        star (U t)*U t=1 → U t*star (U t)=1 →
        star (V t)*V t=1 → V t*star (V t)=1 →
      let Ω₀ := exteriorTiltProductONB (Site L) (0:ExcConfig (Site L))
      U t Ω₀=V t Ω₀ →
      ∀ Y : ExteriorSpinHilbert (Site L),
        exteriorVUProductNumber (V t) Y≤C*exteriorVUProductNumber (U t) Y := by
  obtain ⟨ε,hε,hCut⟩ := exterior_vu_locality_composition CU CV a hCU hCV ha
  obtain ⟨D,hD,hNum⟩ := exterior_tilted_tensor_number_bound
  refine ⟨(D*ε)^2,by positivity,?_⟩
  intro L b U V hU hV t ht hUU hUU' hVV hVV' Ω₀ hΩ Y
  let F := U t
  let G := V t
  let n := exteriorTiltVacuumComplement (ι:=Site L)
  let A (i : Site L) := star F*(G*n i*star G)*F
  have hG₁ (x : ExteriorSpinHilbert (Site L)) : star G (G x)=x :=
    congrFun (congrArg DFunLike.coe hVV) x
  have hF₂ (x : ExteriorSpinHilbert (Site L)) : F (star F x)=x :=
    congrFun (congrArg DFunLike.coe hUU') x
  have hFiso (x : ExteriorSpinHilbert (Site L)) : ‖star F x‖=‖x‖ :=
    exterior_tilt_norm_of_unitary_apply (star F) x (by simpa only [star_star] using hUU')
  have hGiso (x : ExteriorSpinHilbert (Site L)) : ‖G x‖=‖x‖ :=
    exterior_tilt_norm_of_unitary_apply G x hVV
  have hn (i : Site L) : n i Ω₀=0 := by
    change exteriorTiltVacuumComplement i (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L)))=0
    rw [exterior_tilt_product_onb_excited]
    simp
  have hvac (i : Site L) : A i Ω₀=0 := by
    change star F (G (n i (star G (F Ω₀))))=0
    rw [show F Ω₀=G Ω₀ from hΩ,hG₁,hn,map_zero,map_zero]
  have hloc (i : Site L) (l : ℕ) :
      ∃ A₀,exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) A₀ ∧
        ‖A i-A₀‖≤ε/(1+(l:ℝ))^4 :=
    hCut L b U V hU hV t ht hUU hVV' i l (n i)
      (exterior_tilt_vacuum_complement_local i) (exterior_tilt_vacuum_complement_norm i)
  have h := hNum L b A ε hε hvac hloc (star F Y)
  have hTerm (i : Site L) : ‖A i (star F Y)‖=‖n i (star G Y)‖ := by
    change ‖star F (G (n i (star G (F (star F Y)))))‖=_
    rw [hF₂,hFiso,hGiso]
  simp_rw [hTerm] at h
  exact h

/-- The V-frame convention used by the entropy derivative is exactly
the same product number, including the Weyl basis and vectorization. -/
theorem exterior_vu_product_number_excitation_frame (W : ExteriorLROp (Site L))
    (hW : star W*W=1 ∧ W*star W=1) (Y : SpinCutMatrix (Site L)) :
    excitationTransportedNumber ((entropyFlowProductFrame L).trans (entropyFlowUnitaryIsometry W hW)) Y=
      exteriorVUProductNumber W (gaussianVectorizeEquiv _ Y) := by
  unfold exteriorVUProductNumber
  rw [exterior_tilt_number_mass_exact]
  rfl

/-- Apply a native U-number estimate (not just a spectral gap) to the
actual V-frame entropy estimate through the proven comparison. -/
theorem exterior_vu_number_to_parent {Q : SpinCutMatrix (Site L)}
    (U V : ExteriorLROp (Site L)) (c d : ℝ) (hc : 0≤c)
    (hCmp : ∀ Y : ExteriorSpinHilbert (Site L),exteriorVUProductNumber V Y≤c*exteriorVUProductNumber U Y)
    (hEn : ∀ Y : SpinCutMatrix (Site L),exteriorVUProductNumber U (gaussianVectorizeEquiv _ Y)≤
      d*gaussianParentForm Q (pauliProposals L) Y) :
    ∀ Y : SpinCutMatrix (Site L), exteriorVUProductNumber V (gaussianVectorizeEquiv _ Y)≤
      (c*d)*gaussianParentForm Q (pauliProposals L) Y := by
  intro Y
  exact (hCmp _).trans ((mul_le_mul_of_nonneg_left (hEn Y) hc).trans_eq (by ring))

end TFIMCKG
