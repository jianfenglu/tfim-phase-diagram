module
public import TFIMCKG.OrderedDisplacedSquareIncidence

/-! Generic measurability of the original inside/exterior Boltzmann
weights. Kept outside the offset chart to avoid expanding finite
geometric incidence while typechecking the stochastic algebra. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators NNReal Interval

variable {A B E F H L : Type} [Fintype A] [DecidableEq A] [Nonempty A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype B] [DecidableEq B] [Nonempty B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [Fintype E] [Fintype F] [Fintype H] [Fintype L]

theorem orderedPhysicalBoundedColumnIntegral_measurable
    {X : Type} [MeasurableSpace X] (F : X→ℝ→ℝ) (C : ℝ)
    (hMeas : ∀ t,Measurable (fun p=>F p t))
    (hBound : ∀ p t,|F p t|≤C)
    (hJump : ∀ p,OrderedFiniteJump (F p)) :
    Measurable (fun p=>∫t in (0:ℝ)..1,F p t) := by
  let G (M : ℕ) (p : X) := (∑ j : Fin (M+1),F p (orderedWorldlineStepTime M j))/((M:ℝ)+1)
  have hG (M : ℕ) : Measurable (G M) :=
    (Finset.measurable_sum _ (fun j _=>hMeas (orderedWorldlineStepTime M j))).div_const _
  apply measurable_of_tendsto_metrizable hG
  apply tendsto_pi_nhds.mpr
  intro p
  exact orderedWorldline_meshAverage_tendsto (F p) C (hBound p) (hJump p)

private theorem orderedPhysicalSpinProduct_abs (a b : Bool) : |spin a*spin b|≤1 := by
  cases a <;> cases b <;> norm_num [spin]

theorem orderedPoissonPhysicalInsideWeight_measurable
    (s d : E→A) (c : H→A) (f : H→B) (K : ℝ) :
    Measurable (fun p : OrderedPoissonWorldlineSample A×OrderedPoissonWorldlineSample B=>
      Real.exp (orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath p.1)
        (fun i=>orderedPoissonWorldlinePath p.2 (f i)))) := by
  let X := OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B
  let P (p : X) := orderedPoissonWorldlinePath p.1
  let Q (p : X) := orderedPoissonWorldlinePath p.2
  have hP (x : A) (t : ℝ) : Measurable (fun p=>spin (P p x t)) :=
    ((measurable_of_countable spin).comp (orderedPoissonWorldlinePath_measurable x t)).comp measurable_fst
  have hQ (x : B) (t : ℝ) : Measurable (fun p=>spin (Q p x t)) :=
    ((measurable_of_countable spin).comp (orderedPoissonWorldlinePath_measurable x t)).comp measurable_snd
  have hI (e : E) : Measurable (fun p : X=>∫t in (0:ℝ)..1,spin (P p (s e) t)*spin (P p (d e) t)) :=
    orderedPhysicalBoundedColumnIntegral_measurable _ 1 (fun t=>(hP (s e) t).mul (hP (d e) t))
      (fun _ _=>orderedPhysicalSpinProduct_abs _ _)
      (fun p=>orderedFiniteJump_mul (orderedPoissonWorldline_spin_finiteJump p.1 (s e))
        (orderedPoissonWorldline_spin_finiteJump p.1 (d e)))
  have hC (i : H) : Measurable (fun p : X=>∫t in (0:ℝ)..1,spin (P p (c i) t)*spin (Q p (f i) t)) :=
    orderedPhysicalBoundedColumnIntegral_measurable _ 1 (fun t=>(hP (c i) t).mul (hQ (f i) t))
      (fun _ _=>orderedPhysicalSpinProduct_abs _ _)
      (fun p=>orderedFiniteJump_mul (orderedPoissonWorldline_spin_finiteJump p.1 (c i))
        (orderedPoissonWorldline_spin_finiteJump p.2 (f i)))
  apply Real.measurable_exp.comp
  unfold orderedWorldlineSignedEnergy
  exact (((Finset.measurable_sum _ (fun e _=>hI e)).add
    (Finset.measurable_sum _ (fun i _=>hC i))).const_mul K)

theorem orderedPoissonPhysicalOutsideWeight_measurable
    (u v : F→B) (ell : L→B) (K : ℝ) (b : L→ℝ→Bool)
    (hb : ∀ j,OrderedFiniteJump (fun t=>spin (b j t))) :
    Measurable (fun w : OrderedPoissonWorldlineSample B =>
      Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath w) b)) := by
  let O := fun w : OrderedPoissonWorldlineSample B =>
    Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath w) b)
  let rb := fun w : OrderedPoissonWorldlineSample B=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  have hrb : Measurable rb := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 _)
  have hfun : O=fun w=>Real.exp (orderedRationalWorldlineEnergy u v ell K b (rb w)) := by
    funext w
    exact congrArg Real.exp (orderedRationalWorldlineEnergy_read u v ell K b _
      (orderedPoissonWorldline_spin_finiteJump w) hb).symm
  change Measurable O
  rw [hfun]
  exact Real.measurable_exp.comp ((orderedRationalWorldlineEnergy_measurable u v ell K b).comp hrb)

end TFIMCKG
