module
public import TFIMCKG.OrderedFKPosteriorSeparatedArms
public import TFIMCKG.OrderedFKConditionalDeficit
public import TFIMCKG.OrderedFKNeighborThreeTests

/-! Assemble the actual low-count and long-arm deficit for one
comparison box from registered short trials and all its physical
dyadic tests under the same exterior-conditioned law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators

variable {V E X I : Type*} [Fintype E] [Fintype I] [Nonempty I]
  [MeasurableSpace (E→Bool)] [MeasurableSingletonClass (E→Bool)]

def orderedFKRegUniqueFailure (s d : E→V) (dist : V→V→ℕ) (R : Set V)
    (x : V) (collar : ℕ→ℕ) (j : ℕ) (a : E→Bool) : Prop :=
  orderedFKRadialTwoArmFailure s d (dist x)
    (orderedAnnulusRegionMask s d (fun v=>dist x v≤collar j)
      (orderedAnnulusRegionMask s d (·∈R) a)) j

def orderedFKRegOutgoingFailure (s d : E→V) (dist : V→V→ℕ) (R : Set V)
    (x : V) (j : ℕ) (a : E→Bool) : Prop :=
  ¬orderedFKRadialLongFace s d (dist x) (orderedAnnulusRegionMask s d (·∈R) a) j

structure OrderedRegisteredArmBudget
    (s d : E→V) (dist : V→V→ℕ) (R : Set V) (query : X→V) (block : Finset X)
    (r T : ℕ) (color : X→I) (trial : X→Set E) (collar : ℕ→ℕ)
    (w : (E→Bool)→ℝ) (A : (E→Bool)→Prop) (m U C c : ℝ) : Prop where
  short_reads : ∀ x,OrderedFKReadsOn (trial x)
    (fun a=>¬orderedFKBlockLocalArm s d dist a R query r x)
  exterior_reads : ∀ x∈block,OrderedFKReadsOn (trial x)ᶜ A
  short_separation : ∀ x∈block,∀ y∈block,x≠y→color x=color y→ Disjoint (trial x) (trial y)
  short_seed : ∀ x∈block,∀ P,OrderedFKReadsOn (trial x)ᶜ P →
    0<orderedMeasuredEventMass w P →
    orderedMeasuredCondMass w P (fun a=>¬orderedFKBlockLocalArm s d dist a R query r x)≤1-3*m/4
  collar_fit : ∀ j,r≤j→ j<T→ j≤collar j
  local_uniqueness : ∀ x∈block,∀ j,r≤j→ j<T→
    orderedMeasuredCondMass w A (orderedFKRegUniqueFailure s d dist R (query x) collar j)≤U/(j:ℝ)^3
  local_face : ∀ x∈block,∀ j,r≤j→ j<T→
    orderedMeasuredCondMass w A (orderedFKRegOutgoingFailure s d dist R (query x) j)≤C*Real.exp (-c*(j:ℝ))

theorem orderedFKRegisteredArm_pays_two_block_tests
    (s d : E→V) (dist : V→V→ℕ) (R : Set V) (query : X→V) (block : Finset X)
    (r T : ℕ) (hr : 0<r) (hT : r≤T) (hZero : ∀ x,dist x x=0)
    (hNear : ∀ x e,dist x (s e)≤dist x (d e)+1 ∧ dist x (d e)≤dist x (s e)+1)
    (color : X→I) (trial : X→Set E) (collar : ℕ→ℕ)
    (w : (E→Bool)→ℝ) (hw : ∀ a,0≤w a) (A : (E→Bool)→Prop)
    (hA : 0<orderedMeasuredEventMass w A)
    (m U C c N : ℝ) (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hU : 0≤U) (hC : 0≤C) (hc : 0<c) (hN : 0<N) (hSize : (block.card:ℝ)=N)
    (hReg : OrderedRegisteredArmBudget s d dist R query block r T color trial collar w A m U C c) :
    orderedMeasuredCondMass w A (orderedFKBlockLowCount s d dist R query r block (m*N))≤
      Real.exp (-(m*N/(40*(Fintype.card I:ℝ)))) ∧
    orderedMeasuredCondMass w A (orderedFKBlockLongLoss s d dist R query r T block (m*N))≤
      8*(2*(U+C*(Nat.factorial 3:ℝ)/c^3)/(r:ℝ)^3)/m := by
  let P (x : X) (a : E→Bool) := orderedFKBlockLocalArm s d dist a R query r x
  let Q (x : X) (a : E→Bool) := orderedFKBlockLocalArm s d dist a R query T x
  constructor
  · have hShort := orderedFKPosterior_short_lower_tail w hw A hA trial P block color m hm.le hm₁
      hReg.short_reads hReg.exterior_reads hReg.short_separation hReg.short_seed
    rw [hSize] at hShort
    apply le_trans _ hShort
    apply orderedMeasured_condMass_mono w hw A hA
    intro a ha
    exact ha.le
  · let ε := 2*(U+C*(Nat.factorial 3:ℝ)/c^3)/(r:ℝ)^3
    have hε : 0≤ε := by unfold ε; positivity
    have hS (x : X) (hx : x∈block) : orderedMeasuredCondMass w A
        (fun a=>P x a∧¬Q x a)≤ε := by
      have h := orderedFKConditionalDeficit_of_dyadic w hw A s d (dist (query x))
        (fun a=>orderedAnnulusRegionMask s d (·∈R) a) (query x) (hNear _) (hZero _) collar
        r T 3 hr hT (by decide) U C c hU hC hc hReg.collar_fit
        (hReg.local_uniqueness x hx) (hReg.local_face x hx)
      exact h
    have hLong := orderedFKConditionalDeficit_bound w hw A P Q block (m*N/8) ε
      (by positivity) hε hS
    rw [hSize] at hLong
    have hEq : N*ε/(m*N/8)=8*ε/m := by field_simp
    rw [hEq] at hLong
    change _≤8*ε/m
    apply le_trans _ hLong
    apply orderedMeasured_condMass_mono w hw A hA
    intro a ha
    have hCountEq : orderedFKCount block (fun x ω=>P x ω∧¬Q x ω) a =
        (((block.filter fun x=>orderedFKBlockLocalArm s d dist a R query r x ∧
          ¬orderedFKBlockLocalArm s d dist a R query T x).card):ℝ) := by
      unfold orderedFKCount
      apply congrArg (Nat.cast : ℕ→ℝ)
      apply congrArg Finset.card
      ext x
      simp [P,Q]
    rw [hCountEq]
    exact ha

end TFIMCKG
