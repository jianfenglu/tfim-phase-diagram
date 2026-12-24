module
public import TFIMCKG.OrderedPeriodicTwoBlockReferences
public import TFIMCKG.OrderedFKOneBoxBudget

/-! Produce the exact hExt requested by the neighboring closed-edge
theorem, using the actual registered periodic comparison charts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

theorem orderedPeriodic_center_unique_for_test
    {L M B j : ℕ} [NeZero L] (h : 2*B+3≤L) (hj : j≤B)
    (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : Set (FKTrotterVertex L M)) (x : Site L) (P : (FKTrotterEdge L M .periodic→Bool)→Prop)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst R)ᶜ P)
    (hPos : OrderedPeriodicOutsidePositive K g P)
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤B→ z∈R)
    (hU : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M j) δ) :
    OrderedPeriodicCondCeiling K g P
      (orderedFKBlockTwoArmFailure fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic)
        R (orderedTorusSeamPoint L M x) j) δ := by
  have hRef := orderedFKPeriodic_registered_unique_bound (fun _=>B) h hj M x K g δ hK hg R P hFit hP hU hPos
  refine orderedPeriodic_condTest_imp L M K g hK hg P _ _ δ hPos ?_ hRef
  intro w hBad
  exact orderedFKRadialTwoArmFailure_of_ambient fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x))
    (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈R) w) hj hBad

theorem orderedPeriodic_neighbor_oneBox_of_references
    {L M r j T R₀ A_U A_F B : ℕ} [NeZero L] (hB : 2*B+3≤L) (hj : j≤B)
    (K g m U C c N δ : ℝ) (hK : 0≤K) (hg : 0<g) (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hU : 0≤U) (hC : 0≤C) (hc : 0<c) (hN : 0<N) (hr : 0<r) (hT : r≤T)
    (R : Set (FKTrotterVertex L M)) (x : Site L) (blocks : Bool→Finset (Site L))
    (hSize : ∀ t,((blocks t).card:ℝ)=N)
    (P : (FKTrotterEdge L M .periodic→Bool)→Prop)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst R)ᶜ P)
    (hPos : OrderedPeriodicOutsidePositive K g P)
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤B→ z∈R)
    (hCenter : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M j) δ)
    (hRef : ∀ t,OrderedPeriodicBlockReference L M K g m U C c R (blocks t) r T R₀ A_U A_F) :
    OrderedPeriodicCondCeiling K g P
      (fun w=>¬orderedFKBlockGeometryGood fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic)
        w R (orderedTorusSeamPoint L M) (orderedTorusSeamPoint L M x) r j T blocks (m*N))
      (δ+2*Real.exp (-(m*N/(40*((2*R₀+1)^2:ℕ))))+2*(8*(2*(U+C*(Nat.factorial 3:ℝ)/c^3)/(r:ℝ)^3)/m)) := by
  letI : MeasurableSpace (FKTrotterEdge L M .periodic→Bool) := ⊤
  letI : MeasurableSingletonClass (FKTrotterEdge L M .periodic→Bool) := ⟨fun _=>trivial⟩
  have hw : ∀ w,0≤orderedTorusBondLaw L M K g w := fun w=>div_nonneg
    (fkFreeBondMarginal_nonneg _ _ _ (fkTrotterCoupling_nonneg hK hg) w)
    (fkFreePartition_pos _ _ _ (fkTrotterCoupling_nonneg hK hg)).le
  have hTest (t : Bool) := orderedFKRegisteredArm_pays_two_block_tests fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic) R (orderedTorusSeamPoint L M) (blocks t) r T hr hT
    (orderedTrotterSupMetric_zero _) (orderedTrotterSupMetric_near _) _ _ _ _
    hw P hPos m U C c N hm hm₁ hU hC hc hN (hSize t)
    (orderedPeriodicBlockReference_registered K g m U C c hK hg R (blocks t) r T R₀ A_U A_F P hP hPos (hRef t))
  have hCard : Fintype.card (Fin (2*R₀+1)×Fin (2*R₀+1))=(2*R₀+1)^2 := by
    simp [Fintype.card_prod,pow_two]
  apply orderedFKBlockGeometry_bad_conditional_budget _ hw P hPos fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic) R (orderedTorusSeamPoint L M) (orderedTorusSeamPoint L M x)
    r j T blocks (m*N) δ _ _
    (orderedPeriodic_center_unique_for_test hB hj K g δ hK hg R x P hP hPos hFit hCenter)
  · intro t
    have hS := (hTest t).1
    rwa [hCard] at hS
  · exact fun t=>(hTest t).2

end TFIMCKG
