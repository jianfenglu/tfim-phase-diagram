module
public import TFIMCKG.OrderedDomainWireAverage
public import TFIMCKG.OrderedFKIntrinsicBoundary
public import TFIMCKG.OrderedDyadicPhysicalArms
public import TFIMCKG.OrderedBlockArmMoments

/-! Initial centered short-arm supply, separated from the face
probability. The equilibrium input is one fixed free-box lower
bound; arbitrary exteriors cannot decrease the success probability. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKRadialArm_mono {V E : Type*} (s d : E → V) (r : V → ℕ)
    (x : V) (n : ℕ) {a b : E → Bool} (hab : a≤b)
    (ha : orderedFKRadialArm s d r a x n) : orderedFKRadialArm s d r b x n := by
  obtain ⟨y,hy,h⟩ := ha
  refine ⟨y,hy,fkIntrinsicConnected_mono ?_ h⟩
  intro e
  by_cases he : r (s e)≤n ∧ r (d e)≤n
  · simpa [orderedAnnulusRegionMask,he] using hab e
  · simp [orderedAnnulusRegionMask,he]

def orderedFKShortArmMissing {V E : Type*} (s d : E → V) (r : V → ℕ) (x : V) (n : ℕ)
    (a : E → Bool) : ℝ :=
  if ¬orderedFKRadialArm s d r a x n then 1 else 0

theorem orderedFKShortArmMissing_antitone {V E : Type*} (s d : E → V) (r : V → ℕ)
    (x : V) (n : ℕ) : Antitone (orderedFKShortArmMissing s d r x n) := by
  intro a b hab
  unfold orderedFKShortArmMissing
  by_cases hA : orderedFKRadialArm s d r a x n
  · simp [hA,orderedFKRadialArm_mono s d r x n hab hA]
  · simp only [hA,not_false_eq_true,ite_true]
    split <;> norm_num

theorem orderedFK_shortArm_exterior_missing_le {X V E G : Type*}
    [Fintype X] [Fintype V] [Fintype E] [Fintype G]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e,0≤J e) (r : V → ℕ) (x : V) (n : ℕ)
    (i : V → X) (S D : G → X) (K : G → ℝ) (hK : ∀ e,0≤K e) (P : (G → Bool) → Prop)
    (q : ℝ) (hFree : fkFreeAverage s d J (orderedFKShortArmMissing s d r x n)≤q) :
    let F := orderedFKShortArmMissing s d r x n
    let w := fkBoundarySliceWeight (Sum.elim (i∘s) S) (Sum.elim (i∘d) D) (Sum.elim J K)
    0<(∑ b,if P b then finiteSlicePartition w b else 0) →
      finiteExteriorMean w (fun a=>F a.1) P≤q := by
  intro F w hP
  apply ordered_domain_wire_exterior_bound i s d S D J K hJ hK F
    (by intro a; unfold F orderedFKShortArmMissing; split <;> norm_num) P q hP
  intro b _ _
  let ext := fkClusterSetoid S D b
  let V' := OrderedExteriorWirePair ext i
  let s' := Sum.elim s (orderedExteriorWireSrc ext i)
  let d' := Sum.elim d (orderedExteriorWireDst ext i)
  let L : V' → ℝ := fun _=>1
  let K' := Sum.elim J L
  have hK' : ∀ e,0≤K' e := by
    rintro (e|e)
    · exact hJ e
    · norm_num [K',L]
  have hZ := orderedFKWireSliceAllOpen_pos s' d' K' hK' (fun _=>by norm_num [K',L])
  exact (orderedFKIntrinsicSlice_decreasing_le_free s' d' K' hK' (fun _=>true) hZ F
    (orderedFKShortArmMissing_antitone s d r x n)
    (by intro a; unfold F orderedFKShortArmMissing; split <;> norm_num)).trans hFree

/-- Successive conditioning of an actually separated class. The
hStep estimate is multiplied by the actual old intersection mass,
so vanishing exterior mass is harmless. -/
theorem orderedSeparated_shortMissing_product {Ω U : Type*} [Fintype Ω]
    (w : Ω→ℝ) (F : U→Ω→Prop) (S : Finset U) (q : ℝ) (hq : 0≤q)
    (hW : (∑ ω,w ω)≤1)
    (hStep : ∀ i∈S, ∀ T⊆S, i∉T →
      (∑ ω,w ω*orderedArmFailureIndicator (F i ω ∧ ∀ j∈T,F j ω)) ≤
        q*(∑ ω,w ω*orderedArmFailureIndicator (∀ j∈T,F j ω))) :
    ∀ T⊆S, (∑ ω,w ω*orderedArmFailureIndicator (∀ j∈T,F j ω))≤q^T.card := by
  intro T hT
  induction T using Finset.induction_on with
  | empty => simpa [orderedArmFailureIndicator] using hW
  | insert a T ha ih =>
    have haS : a∈S := hT (Finset.mem_insert_self _ _)
    have hTS : T⊆S := fun _ h => hT (Finset.mem_insert_of_mem h)
    rw [Finset.card_insert_of_notMem ha,pow_succ']
    simp_rw [Finset.forall_mem_insert]
    exact (hStep a haS T hTS ha).trans (mul_le_mul_of_nonneg_left (ih hTS) hq)

end TFIMCKG
