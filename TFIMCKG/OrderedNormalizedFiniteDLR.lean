module
public import TFIMCKG.OrderedThermodynamicCylinderDLR
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite-volume source of the cylinder identity: a normalized
joint Gibbs density relative to a product reference. The exterior
interaction factor may be arbitrary; after fixing the exterior it
cancels exactly, leaving the normalized signed interior specification. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical ENNReal

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

def orderedFiniteWorldlineJointDensity (W : A×B→ℝ) (O : B→ℝ) (p : A×B) : ℝ := W p*O p.2

def orderedFiniteWorldlineJointLaw (ν : Measure A) (η : Measure B)
    (W : A×B→ℝ) (O : B→ℝ) : Measure (A×B) :=
  let D := orderedFiniteWorldlineJointDensity W O
  (ν.prod η).withDensity
    (fun p=>ENNReal.ofReal (D p / (∫ q,D q ∂ν.prod η)))

def orderedFiniteWorldlineInteriorMean (ν : Measure A)
    (W : A×B→ℝ) (F : A→ℝ) (y : B) : ℝ :=
  (∫ a,W (a,y)*F a ∂ν)/(∫ a,W (a,y) ∂ν)

/-- Inner reweighting under a genuinely fixed exterior. The two
integrands are integrable automatically for bounded finite-box
Gibbs weights/tests; their precise names are retained here. -/
theorem orderedFiniteWorldlineJointLaw_test
    (ν : Measure A) (η : Measure B) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (W : A×B→ℝ) (O : B→ℝ) (F : A→ℝ) (P : B→ℝ)
    (hW : Measurable W) (hO : Measurable O) (hWp : ∀ q,0≤W q) (hOp : ∀ y,0≤O y)
    (hZ : 0<∫ q,orderedFiniteWorldlineJointDensity W O q ∂ν.prod η)
    (hD : ∀ y,0<∫ a,W (a,y) ∂ν)
    (hIF : Integrable (fun q=>((O q.2 * P q.2))*(W q * F q.1)) (ν.prod η))
    (hIQ : Integrable (fun q=>(O q.2 * P q.2)*
      (W q * orderedFiniteWorldlineInteriorMean ν W F q.2)) (ν.prod η)) :
    (∫ q,P q.2*F q.1 ∂orderedFiniteWorldlineJointLaw ν η W O) =
    (∫ q,P q.2*orderedFiniteWorldlineInteriorMean ν W F q.2
      ∂orderedFiniteWorldlineJointLaw ν η W O) := by
  let D := orderedFiniteWorldlineJointDensity W O
  let z := ∫ q,D q ∂ν.prod η
  have hDen : Measurable (fun p=>ENNReal.ofReal (D p/z)) :=
    ((hW.mul (hO.comp measurable_snd)).div_const z).ennreal_ofReal
  have ht : ∀ᵐ p ∂ν.prod η, ENNReal.ofReal (D p/z)<⊤ := ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  unfold orderedFiniteWorldlineJointLaw
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hDen ht,
    integral_withDensity_eq_integral_toReal_smul hDen ht]
  have hNorm (G : A×B→ℝ) :
      (∫ q,(ENNReal.ofReal (D q/z)).toReal • (P q.2 * G q) ∂ν.prod η) =
        z⁻¹*(∫q,(O q.2*P q.2)*(W q*G q) ∂ν.prod η) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun q=>?_ )
    have hn : 0≤D q/z := div_nonneg (mul_nonneg (hWp q) (hOp q.2)) hZ.le
    change (ENNReal.ofReal (D q/z)).toReal • (P q.2*G q) =
      z⁻¹*((O q.2*P q.2)*(W q*G q))
    rw [ENNReal.toReal_ofReal hn,smul_eq_mul]
    unfold D orderedFiniteWorldlineJointDensity
    ring
  change (∫ q,(ENNReal.ofReal (D q/z)).toReal • (P q.2*F q.1) ∂ν.prod η) =
    (∫ q,(ENNReal.ofReal (D q/z)).toReal •
      (P q.2*orderedFiniteWorldlineInteriorMean ν W F q.2) ∂ν.prod η)
  rw [hNorm (fun q=>F q.1),hNorm (fun q=>orderedFiniteWorldlineInteriorMean ν W F q.2)]
  congr 1
  rw [integral_prod_symm _ hIF,integral_prod_symm _ hIQ]
  apply integral_congr_ae
  refine ae_of_all _ (fun y=>?_ )
  simp_rw [integral_const_mul,integral_mul_const]
  congr 1
  unfold orderedFiniteWorldlineInteriorMean
  field_simp [(hD y).ne']

/-- Specialize to a cylinder measurable with respect to the observed
exterior. Taking the cylinder before expanding the density ensures
the same exterior factor and the same normalizer on both sides. -/
theorem orderedFiniteWorldlineJointLaw_cylinder
    (ν : Measure A) (η : Measure B) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (W : A×B→ℝ) (O : B→ℝ) (F : A→ℝ) (S : Set B) (hS : MeasurableSet S)
    (hW : Measurable W) (hO : Measurable O) (hWp : ∀ q,0≤W q) (hOp : ∀ y,0≤O y)
    (hZ : 0<∫ q,orderedFiniteWorldlineJointDensity W O q ∂ν.prod η)
    (hD : ∀ y,0<∫ a,W (a,y) ∂ν)
    (hIF : Integrable (fun q=>((O q.2 * S.indicator 1 q.2))*(W q * F q.1)) (ν.prod η))
    (hIQ : Integrable (fun q=>(O q.2 * S.indicator 1 q.2)*
      (W q * orderedFiniteWorldlineInteriorMean ν W F q.2)) (ν.prod η)) :
    (∫ q in Prod.snd ⁻¹' S,F q.1 ∂orderedFiniteWorldlineJointLaw ν η W O) =
    (∫ q in Prod.snd ⁻¹' S,orderedFiniteWorldlineInteriorMean ν W F q.2
      ∂orderedFiniteWorldlineJointLaw ν η W O) := by
  rw [← integral_indicator (measurable_snd hS),← integral_indicator (measurable_snd hS)]
  have h (G : A×B→ℝ) :
      (Prod.snd ⁻¹' S).indicator G = fun q=>S.indicator 1 q.2*G q := by
    funext q
    by_cases h : q.2∈S <;> simp [h,Set.indicator]
  rw [h,h]
  exact orderedFiniteWorldlineJointLaw_test ν η W O F (S.indicator 1) hW hO hWp hOp hZ hD hIF hIQ

/-- A finite actual law embedded in the common path space yields
the exact finite cylinder identity needed for the limit theorem. The
exterior scope is registered as a literal preimage of the cylinder. -/
theorem orderedFiniteWorldlineJointLaw_pushforward_cylinder
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure A) (η : Measure B) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (W : A×B→ℝ) (O : B→ℝ) (F : A→ℝ) (τ : A×B→Ω) (hτ : Measurable τ)
    (G Q : Ω→ℝ) (hG : Measurable G) (hQ : Measurable Q)
    (C : Set Ω) (hC : MeasurableSet C) (S : Set B) (hS : MeasurableSet S)
    (hOut : τ ⁻¹' C = Prod.snd ⁻¹' S)
    (hObs : ∀ q,G (τ q)=F q.1)
    (hKernel : ∀ q,Q (τ q)=orderedFiniteWorldlineInteriorMean ν W F q.2)
    (hW : Measurable W) (hO : Measurable O) (hWp : ∀ q,0≤W q) (hOp : ∀ y,0≤O y)
    (hZ : 0<∫ q,orderedFiniteWorldlineJointDensity W O q ∂ν.prod η)
    (hD : ∀ y,0<∫ a,W (a,y) ∂ν)
    (hIF : Integrable (fun q=>((O q.2 * S.indicator 1 q.2))*(W q * F q.1)) (ν.prod η))
    (hIQ : Integrable (fun q=>(O q.2 * S.indicator 1 q.2)*
      (W q * orderedFiniteWorldlineInteriorMean ν W F q.2)) (ν.prod η)) :
    (∫ w in C,Q w ∂(orderedFiniteWorldlineJointLaw ν η W O).map τ) =
    (∫ w in C,G w ∂(orderedFiniteWorldlineJointLaw ν η W O).map τ) := by
  rw [setIntegral_map hC hQ.aestronglyMeasurable hτ.aemeasurable,
    setIntegral_map hC hG.aestronglyMeasurable hτ.aemeasurable,hOut]
  simpa only [hKernel,hObs] using
    (orderedFiniteWorldlineJointLaw_cylinder ν η W O F S hS hW hO hWp hOp hZ hD hIF hIQ).symm

end TFIMCKG
