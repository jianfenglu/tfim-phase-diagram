module
public import TFIMCKG.OrderedCenteredPhysicalDLRChart

/-! Fixed interior kernel as a measurable function of rational
exterior collar paths. It is the exact original kernel when supplied
with true finite-jump paths, including from finite outer boxes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

abbrev OrderedRationalRodArray (I : Type) := (I×OrderedWorldlineRationalTime)→Bool

def orderedRationalRodJoin {A B : Type} (x : OrderedRationalRodArray A)
    (y : OrderedRationalRodArray B) : OrderedRationalRodArray (A⊕B) :=
  fun z=>match z.1 with | .inl a => x (a,z.2) | .inr b => y (b,z.2)

variable {A E H : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype E] [Fintype H]

def orderedRationalInsideWeightEnergy (s d : E→A) (c : H→A) (K : ℝ)
    (x : OrderedRationalRodArray A) (y : OrderedRationalRodArray H) : ℝ :=
  orderedRationalWorldlineEnergy
    (Sum.elim (Sum.inl ∘ s) (Sum.inl ∘ c))
    (Sum.elim (Sum.inl ∘ d) Sum.inr)
    (Empty.elim : Empty→A⊕H) K Empty.elim (orderedRationalRodJoin x y)

theorem orderedRationalInsideWeightEnergy_measurable (s d : E→A) (c : H→A) (K : ℝ) :
    Measurable (fun w : OrderedRationalRodArray A × OrderedRationalRodArray H =>
      orderedRationalInsideWeightEnergy s d c K w.1 w.2) := by
  unfold orderedRationalInsideWeightEnergy
  apply (orderedRationalWorldlineEnergy_measurable _ _ _ K _).comp
  apply Measurable.of_eval
  rintro ⟨z|z,t⟩
  · exact (measurable_pi_apply (z,t)).comp measurable_fst
  · exact (measurable_pi_apply (z,t)).comp measurable_snd

theorem orderedRationalInsideWeightEnergy_read (s d : E→A) (c : H→A) (K : ℝ)
    (x : A→ℝ→Bool) (y : H→ℝ→Bool)
    (hx : ∀ j,OrderedFiniteJump (fun t=>spin (x j t)))
    (hy : ∀ j,OrderedFiniteJump (fun t=>spin (y j t))) :
    orderedRationalInsideWeightEnergy s d c K (orderedWorldlineRationalRead x)
      (orderedWorldlineRationalRead y) = orderedWorldlineSignedEnergy s d c K x y := by
  let S : E⊕H→A⊕H := Sum.elim (Sum.inl ∘ s) (Sum.inl ∘ c)
  let D : E⊕H→A⊕H := Sum.elim (Sum.inl ∘ d) Sum.inr
  let Z : A⊕H→ℝ→Bool := Sum.elim x y
  have he : orderedRationalRodJoin (orderedWorldlineRationalRead x)
      (orderedWorldlineRationalRead y)=orderedWorldlineRationalRead Z := by
    funext j
    rcases j with ⟨a|a,t⟩ <;> rfl
  have hZ : ∀ j,OrderedFiniteJump (fun t=>spin (Z j t)) := by
    rintro (a|a)
    · exact hx a
    · exact hy a
  unfold orderedRationalInsideWeightEnergy
  rw [he,orderedRationalWorldlineEnergy_read _ _ _ K _ Z hZ (fun j=>Empty.elim j)]
  unfold orderedWorldlineSignedEnergy
  rw [Fintype.sum_sum_type]
  simp [S,D,Z]

def orderedActualRationalInteriorKernel (g : ℝ≥0) (s d : E→A) (c : H→A) (K : ℝ)
    (F : OrderedRationalRodArray A→ℝ) (y : OrderedRationalRodArray H) : ℝ :=
  orderedWorldlineTiltMean (orderedUniformPoissonWorldline A g)
    (fun w=>orderedRationalInsideWeightEnergy s d c K
      (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) y)
    (fun w=>F (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)))

theorem orderedActualRationalInteriorKernel_read (g : ℝ≥0) (s d : E→A) (c : H→A) (K : ℝ)
    (F : OrderedRationalRodArray A→ℝ) (y : H→ℝ→Bool)
    (hy : ∀ j,OrderedFiniteJump (fun t=>spin (y j t))) :
    orderedActualRationalInteriorKernel g s d c K F (orderedWorldlineRationalRead y) =
      orderedWorldlineTiltMean (orderedUniformPoissonWorldline A g)
        (fun w=>orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) y)
        (fun w=>F (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w))) := by
  unfold orderedActualRationalInteriorKernel
  congr 1
  funext w
  exact orderedRationalInsideWeightEnergy_read s d c K (orderedPoissonWorldlinePath w)
    y (orderedPoissonWorldline_spin_finiteJump w) hy

theorem orderedActualRationalInteriorKernel_measurable (g : ℝ≥0) (s d : E→A) (c : H→A) (K : ℝ)
    (F : OrderedRationalRodArray A→ℝ) (hF : Measurable F) :
    Measurable (orderedActualRationalInteriorKernel g s d c K F) := by
  let ν := orderedUniformPoissonWorldline A g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let R := fun w : OrderedPoissonWorldlineSample A =>
    orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro x
    exact orderedPoissonWorldlinePath_measurable x.1 (x.2.1:ℝ)
  have hm := (orderedRationalInsideWeightEnergy_measurable s d c K).comp (hR.prodMap measurable_id)
  have hExp := Real.measurable_exp.comp hm
  have hT : Measurable (fun q : OrderedPoissonWorldlineSample A × OrderedRationalRodArray H=>F (R q.1)) :=
    (hF.comp hR).comp measurable_fst
  unfold orderedActualRationalInteriorKernel orderedWorldlineTiltMean
  exact ((hExp.mul hT).stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable.div
    ((hExp.stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable)

end TFIMCKG
