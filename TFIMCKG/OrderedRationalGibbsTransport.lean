module
public import TFIMCKG.OrderedRationalEnergyDescent
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Transport the exact normalized Gibbs law through the fully
registered rational path chart and the independent product reference.
This is a fixed-box identity, without a scaling or thermodynamic limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal ENNReal BigOperators

section Pushforward
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def orderedNormalizedGibbsWeight (μ : Measure X) (E : X→ℝ) : Measure X :=
  μ.withDensity (fun x=>ENNReal.ofReal (Real.exp (E x)/(∫ y,Real.exp (E y) ∂μ)))

theorem orderedNormalizedGibbsWeight_map (μ : Measure X) (τ : X→Y) (hτ : Measurable τ)
    (E : Y→ℝ) (hE : Measurable E) :
    (orderedNormalizedGibbsWeight μ (E ∘ τ)).map τ =
      orderedNormalizedGibbsWeight (μ.map τ) E := by
  let Z := ∫ y,Real.exp (E y) ∂μ.map τ
  have hf : Measurable (fun y=>Real.exp (E y)) := Real.measurable_exp.comp hE
  have hZ : (∫ x,Real.exp (E (τ x)) ∂μ)=Z :=
    (integral_map hτ.aemeasurable hf.aestronglyMeasurable).symm
  ext S hS
  unfold orderedNormalizedGibbsWeight
  simp only [Function.comp_apply]
  rw [hZ,Measure.map_apply hτ hS,withDensity_apply _ (hτ hS),withDensity_apply _ hS]
  exact (setLIntegral_map hS ((hf.div_const Z).ennreal_ofReal) hτ).symm

end Pushforward

section Physical
variable {A B E F H L : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]
variable [MeasurableSingletonClass (A⊕B)]
variable [Fintype E] [Fintype F] [Fintype H] [Fintype L]

/-- Actual finite ambient Gibbs law on the literal split-incidence
chart. Its pushforward to rational path observations is exactly the
pushforward from the normalized joint product-density law used for
the finite conditional cylinder identity. -/
theorem orderedPhysicalFiniteGibbsLaw_rationalProduct
    (g : ℝ≥0) (K : ℝ) (s d : E→A) (u v : F→B)
    (a : H→A) (b : H→B) (ell : L→B) (fixed : L→ℝ→Bool)
    (hFixed : ∀ j,OrderedFiniteJump (fun t=>spin (fixed j t))) :
    (orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline (A⊕B) g)
      (fun w=>orderedWorldlineSignedEnergy (orderedPhysicalSplitSrc s u a)
        (orderedPhysicalSplitDst d v b) (Sum.inr ∘ ell) K (orderedPoissonWorldlinePath w) fixed)).map
      (fun w=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) =
    (orderedFiniteWorldlineJointLaw (orderedUniformPoissonWorldline A g)
      (orderedUniformPoissonWorldline B g)
      (fun w=>Real.exp (orderedWorldlineSignedEnergy s d a K (orderedPoissonWorldlinePath w.1)
        (fun e=>orderedPoissonWorldlinePath w.2 (b e))))
      (fun w=>Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath w) fixed))).map
      (fun w=>orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)) := by
  let U := orderedUniformPoissonWorldline (A⊕B) g
  let A₀ := orderedUniformPoissonWorldline A g
  let B₀ := orderedUniformPoissonWorldline B g
  let V := A₀.prod B₀
  let RL := fun w : OrderedPoissonWorldlineSample (A⊕B) =>
    orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  let R := fun w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
    orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)
  let S := orderedPhysicalSplitSrc s u a
  let D := orderedPhysicalSplitDst d v b
  let c : L→A⊕B := fun j=>Sum.inr (ell j)
  let Q := orderedRationalWorldlineEnergy S D c K fixed
  let X := fun w : OrderedPoissonWorldlineSample (A⊕B) =>
    orderedWorldlineSignedEnergy S D c K (orderedPoissonWorldlinePath w) fixed
  let Y := fun w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
    orderedWorldlineSignedEnergy S D c K (orderedWorldlineSeparatedPath w) fixed
  let I := fun w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
    Real.exp (orderedWorldlineSignedEnergy s d a K (orderedPoissonWorldlinePath w.1)
      (fun e=>orderedPoissonWorldlinePath w.2 (b e)))
  let O := fun w : OrderedPoissonWorldlineSample B =>
    Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath w) fixed)
  have hL : Measurable RL := by
    apply Measurable.of_eval
    intro z
    exact orderedPoissonWorldlinePath_measurable z.1 (z.2.1:ℝ)
  have hR : Measurable R := by
    apply Measurable.of_eval
    rintro ⟨z|z,t⟩
    · exact (orderedPoissonWorldlinePath_measurable z (t.1:ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable z (t.1:ℝ)).comp measurable_snd
  have hXL : X=Q ∘ RL := by
    funext w
    exact (orderedRationalWorldlineEnergy_read S D c K fixed
      (orderedPoissonWorldlinePath w) (orderedPoissonWorldline_spin_finiteJump w) hFixed).symm
  have hYR : Y=Q ∘ R := by
    funext w
    have hJ (j : A⊕B) : OrderedFiniteJump (fun t=>spin (orderedWorldlineSeparatedPath w j t)) := by
      cases j with
      | inl z => exact orderedPoissonWorldline_spin_finiteJump w.1 z
      | inr z => exact orderedPoissonWorldline_spin_finiteJump w.2 z
    exact (orderedRationalWorldlineEnergy_read S D c K fixed
      (orderedWorldlineSeparatedPath w) hJ hFixed).symm
  have hW : orderedFiniteWorldlineJointDensity I O = fun w=>Real.exp (Y w) := by
    funext w
    exact (orderedPhysicalBoltzmann_split s d u v a b ell K
      (orderedPoissonWorldlinePath w.1) (orderedPoissonWorldlinePath w.2) fixed).symm
  have hJoint : orderedFiniteWorldlineJointLaw A₀ B₀ I O = orderedNormalizedGibbsWeight V Y := by
    unfold orderedFiniteWorldlineJointLaw orderedNormalizedGibbsWeight
    simp only [hW,V]
  change (orderedNormalizedGibbsWeight U X).map RL=(orderedFiniteWorldlineJointLaw A₀ B₀ I O).map R
  have hQ : Measurable Q := orderedRationalWorldlineEnergy_measurable S D c K fixed
  rw [hJoint,hXL,hYR,orderedNormalizedGibbsWeight_map U RL hL Q hQ,
    orderedNormalizedGibbsWeight_map V R hR Q hQ]
  exact congrArg (fun μ=>orderedNormalizedGibbsWeight μ Q) (orderedUniformPoissonRationalProductLaw g)

end Physical
end TFIMCKG
