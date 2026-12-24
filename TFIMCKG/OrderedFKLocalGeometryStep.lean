module
public import TFIMCKG.OrderedFKSeparatedWaveCost
public import TFIMCKG.OrderedBlockPhysicalOccupancy

/-! Local FK geometry, not the observed spin event, is successively
conditioned on the disjoint comparison boxes. This statement exposes
the only remaining probabilistic exterior supplier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E I X : Type*} [Fintype V] [Fintype E]

def OrderedFKReadsOn (S : Set E) (P : (E→Bool)→Prop) : Prop :=
  ∀ w w', (∀ e∈S,w e=w' e) → (P w↔P w')

def orderedFKRegionBonds (s d : E→V) (R : Set V) : Set E :=
  {e | s e∈R ∧ d e∈R}

theorem orderedFKRegionMask_local (s d : E→V) (R : Set V) {w w' : E→Bool}
    (h : ∀ e∈orderedFKRegionBonds s d R,w e=w' e) :
    orderedAnnulusRegionMask s d (·∈R) w=orderedAnnulusRegionMask s d (·∈R) w' := by
  funext e
  by_cases he : s e∈R ∧ d e∈R
  · simp [orderedAnnulusRegionMask,he,h e he]
  · simp [orderedAnnulusRegionMask,he]

def orderedFKBlockGeometryGood (s d : E→V) (dist : V→V→ℕ) (w : E→Bool)
    (R : Set V) (query : X→V) (center : V) (r j T : ℕ)
    (blocks : Bool→Finset X) (M : ℝ) : Prop :=
  (¬orderedFKRadialTwoArmFailure s d (dist center) (orderedAnnulusRegionMask s d (·∈R) w) j) ∧
    (∀ t,M/2≤((blocks t).filter (orderedFKBlockLocalArm s d dist w R query r)).card) ∧
    (∀ t, (((blocks t).filter (fun x=>orderedFKBlockLocalArm s d dist w R query r x ∧
        ¬orderedFKBlockLocalArm s d dist w R query T x)).card:ℝ)≤M/8)

theorem orderedFKBlockGeometryBad_readsOn (s d : E→V) (dist : V→V→ℕ)
    (R : Set V) (query : X→V) (center : V) (r j T : ℕ) (blocks : Bool→Finset X) (M : ℝ) :
    OrderedFKReadsOn (orderedFKRegionBonds s d R)
      (fun w=>¬orderedFKBlockGeometryGood s d dist w R query center r j T blocks M) := by
  intro w w' h
  have he := orderedFKRegionMask_local s d R h
  have hA (k : ℕ) : orderedFKBlockLocalArm s d dist w R query k =
      orderedFKBlockLocalArm s d dist w' R query k := by
    funext x
    unfold orderedFKBlockLocalArm
    rw [he]
  unfold orderedFKBlockGeometryGood
  simp only [hA,he]

theorem orderedFKGeometry_disjoint_comp_measurable
    (S : I→Set E) (Bad : I→(E→Bool)→Prop) (T : Finset I)
    (hRead : ∀ i,OrderedFKReadsOn (S i) (Bad i)) (i : I)
    (hSep : ∀ j∈T,Disjoint (S i) (S j)) :
    OrderedFKReadsOn (S i)ᶜ (fun w=>∀ j∈T,Bad j w) := by
  intro w w' he
  have hEq (j) (hj : j∈T) : Bad j w↔Bad j w' := by
    apply hRead
    intro f hf
    apply he f
    exact fun h => Set.disjoint_left.mp (hSep j hj) h hf
  exact ⟨fun hw j hj=>(hEq j hj).mp (hw j hj),fun hw j hj=>(hEq j hj).mpr (hw j hj)⟩

theorem orderedFKGeometry_intersection_from_exterior
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (S : I→Set E) (Bad : I→(E→Bool)→Prop) (hRead : ∀ i,OrderedFKReadsOn (S i) (Bad i))
    (T : Finset I) (q : ℝ) (hq : 0≤q)
    (hDisj : ∀ i∈T,∀ j∈T,i≠j→Disjoint (S i) (S j))
    (hExterior : ∀ i∈T,∀ P,OrderedFKReadsOn (S i)ᶜ P →
        0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) P →
        orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) P (Bad i)≤q) :
    ∀ U⊆T,orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J)
       (fun w=>∀ i∈U,Bad i w)≤q^U.card := by
  let w := orderedFKNormalizedGeometry s d J
  have hw (a) : 0≤w a :=
    div_nonneg (fkFreeBondMarginal_nonneg s d J hJ a) (fkFreePartition_pos s d J hJ).le
  have hNorm : (∑ a,w a)=1 := by
    unfold w orderedFKNormalizedGeometry
    rw [←Finset.sum_div]
    exact div_self (fkFreePartition_pos s d J hJ).ne'
  intro U hU
  induction U using Finset.induction_on with
  | empty =>
    simpa [orderedMeasuredEventMass] using hNorm.le
  | insert i U hi ih =>
    have hT_i : i∈T := hU (Finset.mem_insert_self _ _)
    have hT_U : U⊆T := fun j hj=>hU (Finset.mem_insert_of_mem hj)
    have hSep : ∀ j∈U,Disjoint (S i) (S j) := by
      intro j hj
      apply hDisj i hT_i j (hT_U hj)
      exact fun h=>hi (h.symm ▸ hj)
    let P := fun a=>∀ j∈U,Bad j a
    have hP := orderedFKGeometry_disjoint_comp_measurable S Bad U hRead i hSep
    have hOne := orderedMeasured_cond_mul_bound w hw P (Bad i) q
      (hExterior i hT_i P hP)
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    simp_rw [Finset.forall_mem_insert]
    exact hOne.trans (mul_le_mul_of_nonneg_left (ih hT_U) hq)

end TFIMCKG
