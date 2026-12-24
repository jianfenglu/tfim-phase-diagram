module
public import TFIMCKG.OrderedActualPoissonSignedEnvelope
public import Mathlib.MeasureTheory.Integral.Prod

/-! Splitting the actual tagged closed Poisson spin reference between
two disjoint sets of physical rods. The finite word law factors
because one enforces even count separately on each rod. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass (A⊕B)]

def orderedWorldlineMeshWordJoin (M : ℕ) :
    (SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M)) ≃
    SpinConfig (GraphFKVertex (A⊕B) M) :=
  (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans
    (Equiv.arrowCongr (Equiv.sumProdDistrib A B (Fin (M+1))).symm (Equiv.refl Bool))

@[simp]
theorem orderedWorldlineMeshWordJoin_left (M : ℕ)
    (p : SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M))
    (x : GraphFKVertex A M) :
    orderedWorldlineMeshWordJoin M p (.inl x.1,x.2)=p.1 x := by
  cases x
  rfl

@[simp]
theorem orderedWorldlineMeshWordJoin_right (M : ℕ)
    (p : SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M))
    (x : GraphFKVertex B M) :
    orderedWorldlineMeshWordJoin M p (.inr x.1,x.2)=p.2 x := by
  cases x
  rfl

theorem orderedPoissonCylinderMass_split (M : ℕ) (r : ℝ≥0)
    (p : SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M)) :
    orderedPeriodicPoissonCylinderMass M r (orderedWorldlineMeshWordJoin M p) =
      orderedPeriodicPoissonCylinderMass M r p.1 * orderedPeriodicPoissonCylinderMass M r p.2 := by
  unfold orderedPeriodicPoissonCylinderMass
  rw [Fintype.card_sum,pow_add]
  let f (z : GraphFKVertex (A⊕B) M) := orderedPoissonParityValue r
    (orderedWorldlineMeshWordJoin M p z) (orderedWorldlineMeshWordJoin M p (z.1,z.2+1))
  let f' : GraphFKVertex A M ⊕ GraphFKVertex B M→ℝ :=
    Sum.elim (fun z=>orderedPoissonParityValue r (p.1 z) (p.1 (z.1,z.2+1)))
      (fun z=>orderedPoissonParityValue r (p.2 z) (p.2 (z.1,z.2+1)))
  have he : (∏ z,f z)=∏ z,f' z := by
    symm
    exact Fintype.prod_equiv (Equiv.sumProdDistrib A B (Fin (M+1))).symm _ _
      (by rintro (⟨x,t⟩|⟨x,t⟩) <;> rfl)
  change _ * (∏ z,f z) = _
  rw [he,Fintype.prod_sum_type]
  simp only [f',Sum.elim_inl,Sum.elim_inr]
  ring

private theorem orderedPoissonCylinderMass_sum_split (M : ℕ) (r : ℝ≥0) :
    (∑ c : SpinConfig (GraphFKVertex (A⊕B) M),orderedPeriodicPoissonCylinderMass M r c)=
      (∑ a : SpinConfig (GraphFKVertex A M),orderedPeriodicPoissonCylinderMass M r a)*
      (∑ b : SpinConfig (GraphFKVertex B M),orderedPeriodicPoissonCylinderMass M r b) := by
  rw [← Fintype.sum_equiv (orderedWorldlineMeshWordJoin (A:=A) (B:=B) M)
    _ _ (fun p=>(orderedPoissonCylinderMass_split M r p).symm),Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

theorem orderedPoissonCylinderLaw_split (M : ℕ) (r : ℝ≥0)
    (p : SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M)) :
    disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass M r) (orderedWorldlineMeshWordJoin M p) =
      disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass M r) p.1 *
      disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass M r) p.2 := by
  unfold disorderedSpinNormalized
  rw [orderedPoissonCylinderMass_split,orderedPoissonCylinderMass_sum_split,div_mul_div_comm]

private theorem orderedUniformPoisson_cycleRegistration (T : Type) [Fintype T] [Nonempty T]
    [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T] (g : ℝ≥0) :
    OrderedPeriodicPoissonCycleRegistration (orderedUniformPoissonWorldline T g) orderedPoissonWorldlinePath g := by
  let r := orderedUniformPoissonRate T g
  let p := orderedUniformPoissonTag T
  let hp := orderedUniformPoissonTag_sum T
  let hr := orderedUniformPoissonRate_tag T g
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    refine ⟨?_⟩
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast hp
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := by
    unfold markedPoissonCircleLaw
    infer_instance
  let _ : IsProbabilityMeasure (orderedPoissonWorldlineRaw r p) :=
    inferInstanceAs (IsProbabilityMeasure ((orderedFairWorldlineSigns T).prod (markedPoissonCircleLaw r p)))
  exact orderedPoisson_cycleRegistration_of_rawCylinders _ _ orderedPoissonWorldlineCloses_measurable _ g
    orderedPoissonWorldlineRead_measurable
    (fun M a=>orderedPoissonWorldlineRaw_closed_cylinder M r p hp g hr a)

theorem orderedUniformPoissonMeshWord_split (M : ℕ) (g : ℝ≥0)
    (F : SpinConfig (GraphFKVertex A M) × SpinConfig (GraphFKVertex B M)→ℝ)
    (hI : Integrable (fun p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
      F (orderedWorldlineRead orderedPoissonWorldlinePath M p.1,
         orderedWorldlineRead orderedPoissonWorldlinePath M p.2))
      ((orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g))) :
    (∫ w, F ((orderedWorldlineMeshWordJoin M).symm
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)) ∂orderedUniformPoissonWorldline (A⊕B) g)=
    (∫ p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B,
      F (orderedWorldlineRead orderedPoissonWorldlinePath M p.1,
         orderedWorldlineRead orderedPoissonWorldlinePath M p.2)
      ∂(orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g)) := by
  let W := orderedWorldlineMeshWordJoin (A:=A) (B:=B) M
  let νA := orderedUniformPoissonWorldline A g
  let νB := orderedUniformPoissonWorldline B g
  let _ : IsProbabilityMeasure νA := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsProbabilityMeasure νB := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum B) g (orderedUniformPoissonRate_tag B g)
  change (∫ w, (F ∘ W.symm) (orderedWorldlineRead orderedPoissonWorldlinePath M w)
    ∂orderedUniformPoissonWorldline (A⊕B) g) = _
  rw [orderedUniformPoisson_cycleRegistration (A⊕B) g M (F ∘ W.symm),integral_prod _ hI]
  have hB (a : SpinConfig (GraphFKVertex A M)) :=
    orderedUniformPoisson_cycleRegistration B g M (fun b=>F (a,b))
  simp_rw [hB]
  rw [orderedUniformPoisson_cycleRegistration A g M (fun a=>disorderedLawMean
    (disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass M (g/((M:ℝ≥0)+1))))
    (fun b=>F (a,b)))]
  let r := g/((M:ℝ≥0)+1)
  let pA := disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass (V:=A) M r)
  let pB := disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass (V:=B) M r)
  let pW := disorderedSpinNormalized (orderedPeriodicPoissonCylinderMass (V:=A⊕B) M r)
  have hp (a : SpinConfig (GraphFKVertex A M)) (b : SpinConfig (GraphFKVertex B M)) :
      pW (W (a,b))=pA a*pB b := orderedPoissonCylinderLaw_split M r (a,b)
  change (∑ c,pW c*F (W.symm c)) = ∑ a,pA a*(∑ b,pB b*F (a,b))
  calc
    _ = ∑ p,pW (W p)*F p := by
      symm
      apply Fintype.sum_equiv W
      intro p
      rw [W.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [hp]
      ring

end TFIMCKG
