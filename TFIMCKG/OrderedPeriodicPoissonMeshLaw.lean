module
public import TFIMCKG.OrderedPeriodicPoissonParity
public import TFIMCKG.OrderedSignedWorldlineReference
public import TFIMCKG.OrderedMarkedPoissonCircle

/-! On the event that all spin paths close, observing all spins on a
periodic time mesh forces precisely the cell parities indicated by the
observed nearest-neighbor spin differences. The denominator conditions
on closure, not on the individual observed spins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [MeasurableSpace Ω]

/-- The unnormalized mass of any prescribed closed spin mesh, by
independence of cell counts and of fair initial signs. A prescribed
closed word is in bijection with its initial signs and compatible cell
parities; normalization is subsequently over all closed words. -/
def orderedPeriodicPoissonCylinderMass (M : ℕ) (r : ℝ≥0)
    (a : SpinConfig (GraphFKVertex V M)) : ℝ :=
  ((1:ℝ)/2)^(Fintype.card V) *
    ∏ z : GraphFKVertex V M, orderedPoissonParityValue r (a z) (a (z.1,z.2+1))

theorem orderedPeriodicPoissonCylinderMass_mul_ising (M : ℕ) (s d : E→V)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (a : SpinConfig (GraphFKVertex V M)) :
    let r := g/((M:ℝ≥0)+1)
    orderedPeriodicPoissonCylinderMass M r a =
      (((1:ℝ)/2)^(Fintype.card V) *
        (Real.exp (-(r:ℝ))*trotterTemporalPrefactor (r:ℝ))^(Fintype.card (GraphFKVertex V M))) *
      disorderedIsingWeight (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _=>0) (g:ℝ)) (fun _=>0) a := by
  dsimp only
  let r := g/((M:ℝ≥0)+1)
  have hr : 0<(r:ℝ) := by dsimp [r]; push_cast; positivity
  have ht : (r:ℝ) = (g:ℝ)/(((M+1:ℕ):ℝ)) := by dsimp [r]; push_cast; rfl
  unfold orderedPeriodicPoissonCylinderMass disorderedIsingWeight fkSpinWeight
  rw [Fintype.prod_sum_type]
  simp only [graphFKCoupling,graphFKSrc,graphFKDst,zero_div,zero_mul,Finset.sum_const_zero,
    Real.exp_zero,Finset.prod_const_one,one_mul,mul_one]
  have hCell (z : GraphFKVertex V M) :
      orderedPoissonParityValue r (a z) (a (z.1,z.2+1)) =
      (Real.exp (-(r:ℝ))*trotterTemporalPrefactor (r:ℝ)) *
        Real.exp (trotterTemporalIsing (r:ℝ)*spin (a z)*spin (a (z.1,z.2+1))) := by
    rw [orderedPoissonParityValue_transfer, transverseKernelFactor_eq_ising (r:ℝ) hr, ← mul_assoc]
  change ((1:ℝ)/2)^(Fintype.card V) * (∏ z, orderedPoissonParityValue r (a z) (a (z.1,z.2+1))) =
    ((1:ℝ)/2)^(Fintype.card V) *
      (Real.exp (-(r:ℝ))*trotterTemporalPrefactor (r:ℝ))^(Fintype.card (GraphFKVertex V M)) *
        ∏ z, Real.exp (trotterTemporalIsing ((g:ℝ)/(((M+1:ℕ):ℝ)))*spin (a z)*spin (a (z.1,z.2+1)))
  rw [← ht]
  simp_rw [hCell,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  ring

theorem orderedPeriodicPoissonCylinderMass_normalized_eq_ising (M : ℕ) (s d : E→V)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) :
    disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass (V:=V) M (g/((M:ℝ≥0)+1))) =
      disorderedSpinNormalized (disorderedIsingWeight (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _=>0) (g:ℝ)) (fun _=>0)) := by
  funext a
  let r := g/((M:ℝ≥0)+1)
  let C := ((1:ℝ)/2)^(Fintype.card V) *
      (Real.exp (-(r:ℝ))*trotterTemporalPrefactor (r:ℝ))^(Fintype.card (GraphFKVertex V M))
  have hC : 0<C := mul_pos (pow_pos (by norm_num) _)
    (pow_pos (mul_pos (Real.exp_pos _) (trotterTemporalPrefactor_pos _)) _)
  have hW (b : SpinConfig (GraphFKVertex V M)) := orderedPeriodicPoissonCylinderMass_mul_ising M s d g hg b
  unfold disorderedSpinNormalized
  simp_rw [hW,← Finset.mul_sum]
  exact mul_div_mul_left _ _ hC.ne'

/-- Exact product-cylinder registration of a common Poisson bridge
measure, with the appropriate raw even-total conditioning. No Ising
expression occurs in this premise. -/
def OrderedPeriodicPoissonCycleRegistration (ν : Measure Ω) (path : Ω→V→ℝ→Bool)
    (g : ℝ≥0) : Prop :=
  ∀ M (F : SpinConfig (GraphFKVertex V M)→ℝ),
    (∫ω,F (orderedWorldlineRead path M ω) ∂ν) =
      disorderedLawMean
        (disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass M (g/((M:ℝ≥0)+1)))) F

theorem orderedWorldlineUnweightedMeshRegistration_of_poissonCycle
    (ν : Measure Ω) (path : Ω→V→ℝ→Bool) (s d : E→V) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (hReg : OrderedPeriodicPoissonCycleRegistration ν path g) :
    OrderedWorldlineUnweightedMeshRegistration ν path s d (g:ℝ) := by
  intro M F
  rw [hReg M F,orderedPeriodicPoissonCylinderMass_normalized_eq_ising M s d g hg]
  rfl

end TFIMCKG
