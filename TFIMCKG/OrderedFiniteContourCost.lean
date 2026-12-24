module
public import TFIMCKG.OrderedPeierlsSelection

/-! Exact finite conditional wave costs. The quotient is taken
in the same measured law as the contour event, and a vanishing
old intersection contributes zero, without division by zero. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {Ω E : Type*} [Fintype Ω]

def orderedMeasuredEventMass (w : Ω→ℝ) (P : Ω→Prop) : ℝ :=
  ∑ ω, if P ω then w ω else 0

def orderedMeasuredCondMass (w : Ω→ℝ) (A F : Ω→Prop) : ℝ :=
  orderedMeasuredEventMass w (fun ω => F ω ∧ A ω) / orderedMeasuredEventMass w A

theorem orderedMeasuredEventMass_nonneg (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (A : Ω→Prop) :
    0≤orderedMeasuredEventMass w A := by
  unfold orderedMeasuredEventMass
  exact Finset.sum_nonneg (fun ω _ => by split <;> simp_all)

theorem orderedMeasuredEventMass_mono (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) {A B : Ω→Prop}
    (h : ∀ ω,A ω→B ω) :
    orderedMeasuredEventMass w A≤orderedMeasuredEventMass w B := by
  unfold orderedMeasuredEventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hA : A ω
  · simp [hA,h ω hA]
  · by_cases hB : B ω <;> simp [hA,hB,hw ω]

theorem orderedMeasured_cond_mul_bound (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (A F : Ω→Prop) (ε : ℝ)
    (h : 0<orderedMeasuredEventMass w A → orderedMeasuredCondMass w A F≤ε) :
    orderedMeasuredEventMass w (fun ω => F ω ∧ A ω)≤ ε*orderedMeasuredEventMass w A := by
  by_cases hA : 0<orderedMeasuredEventMass w A
  · exact (div_le_iff₀ hA).mp (h hA)
  · have h0 : orderedMeasuredEventMass w A=0 := le_antisymm (le_of_not_gt hA)
      (orderedMeasuredEventMass_nonneg w hw A)
    rw [h0,mul_zero]
    exact (orderedMeasuredEventMass_mono w hw (fun _ hh => hh.2)).trans_eq h0

theorem orderedMeasured_separated_closed_cond_cost
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (hW : (∑ ω,w ω)≤1)
    (Closed : E→Ω→Prop) (N : E→Finset E) (ε : ℝ) (hε : 0≤ε)
    (hCond : ∀ e (T : Finset E), e∉T → (∀ f∈T,f∉N e) →
      0<orderedMeasuredEventMass w (fun ω => ∀ f∈T,Closed f ω) →
      orderedMeasuredCondMass w (fun ω => ∀ f∈T,Closed f ω) (Closed e)≤ε) :
    ∀ T : Finset E, (∀ e∈T,∀ f∈T,e≠f→f∉N e) →
      orderedMeasuredEventMass w (fun ω => ∀ e∈T,Closed e ω)≤ε^T.card := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simpa [orderedMeasuredEventMass] using hW
  | insert e T hNe ih =>
    intro hSep
    have hOld : ∀ i∈T,∀ j∈T,i≠j→j∉N i := fun i hi j hj h =>
      hSep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h
    have hNew : ∀ f∈T,f∉N e := fun f hf => hSep e (Finset.mem_insert_self _ _)
      f (Finset.mem_insert_of_mem hf) (fun h => hNe (by rw [h]; exact hf))
    rw [Finset.card_insert_of_notMem hNe,pow_succ']
    simp_rw [Finset.forall_mem_insert]
    exact (orderedMeasured_cond_mul_bound w hw _ _ ε (hCond e T hNe hNew)).trans
      (mul_le_mul_of_nonneg_left (ih hOld) hε)

theorem orderedMeasured_closed_contour_cond_cost
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (hW : (∑ ω,w ω)≤1)
    (Closed : E→Ω→Prop) (N : E→Finset E) (H : ℕ) (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (hSelf : ∀ e,e∈N e) (hSym : ∀ e f,e∈N f↔f∈N e) (hCard : ∀ e,(N e).card≤H)
    (hCond : ∀ e (T : Finset E), e∉T → (∀ f∈T,f∉N e) →
      0<orderedMeasuredEventMass w (fun ω => ∀ f∈T,Closed f ω) →
      orderedMeasuredCondMass w (fun ω => ∀ f∈T,Closed f ω) (Closed e)≤q^H)
    (C : Finset E) : orderedMeasuredEventMass w (fun ω => ∀ e∈C,Closed e ω)≤q^C.card := by
  obtain ⟨T,hT,hSep,hCount⟩ := orderedGreedy_conflict_free N H hSelf hSym hCard C
  calc
    _ ≤ orderedMeasuredEventMass w (fun ω => ∀ e∈T,Closed e ω) :=
      orderedMeasuredEventMass_mono w hw (fun _ h e he => h e (hT he))
    _ ≤ (q^H)^T.card :=
      orderedMeasured_separated_closed_cond_cost w hw hW Closed N (q^H) (pow_nonneg hq _) hCond T hSep
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_of_le_one hq hq₁ hCount

end TFIMCKG
