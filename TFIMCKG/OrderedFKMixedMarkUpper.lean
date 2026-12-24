module
public import TFIMCKG.OrderedFKConditionalBatch

/-! Joint upper bound for arbitrary mixed bridge/death patterns.
The conditioning event may depend on every other edge. No
independence of actual FK bonds and no global normalizer comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

def orderedFKPrescribedMarkUpper (J : ℝ) (b : Bool) : ℝ :=
  if b then 1-Real.exp (-2*J) else 2*Real.exp (-2*J)

theorem orderedFKPrescribedMarkUpper_nonneg {J : ℝ} (hJ : 0≤J) (b : Bool) :
    0≤orderedFKPrescribedMarkUpper J b := by
  cases b
  · simp [orderedFKPrescribedMarkUpper,Real.exp_nonneg]
  · simpa [orderedFKPrescribedMarkUpper,sub_nonneg,Real.exp_le_one_iff] using (show -2*J≤0 by linarith)

theorem orderedFKEventMass_mark_le (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (P : (E→Bool)→Prop) (e : E) (hP : orderedFKDoesNotRead P e) (b : Bool) :
    orderedFKEventMass s d J (fun a => P a ∧ a e=b)≤
      orderedFKPrescribedMarkUpper (J e) b * orderedFKEventMass s d J P := by
  cases b
  · simp only [orderedFKPrescribedMarkUpper,Bool.false_eq_true,if_false]
    refine (orderedFKEventMass_closed_le s d J hJ P e hP).trans
      (mul_le_mul_of_nonneg_right ?_ (orderedFKEventMass_nonneg s d J hJ P))
    unfold orderedFKOpenLower
    rw [sub_div' (show 1+Real.exp (-2*J e)≠0 by positivity)]
    have he : 1*(1+Real.exp (-2*J e))-(1-Real.exp (-2*J e))=2*Real.exp (-2*J e) := by ring
    rw [he]
    exact (div_le_iff₀ (show 0<1+Real.exp (-2*J e) by positivity)).2
      (le_mul_of_one_le_right (by positivity) (by linarith [Real.exp_pos (-2*J e)]))
  · simp only [orderedFKPrescribedMarkUpper,if_true]
    have hL := orderedFKEventMass_closed_ge s d J hJ P e hP
    have hS := orderedFKEventMass_split s d J P (fun a => a e=true)
    rw [orderedFKEventMass_congr s d J (fun a => P a ∧ ¬a e=true)
      (fun a => P a∧a e=false) (fun a=>by cases a e <;> simp)] at hS
    rw [sub_mul]
    linarith only [hL,hS]

def orderedFKPrescribedMarks (S : Finset E) (b : E→Bool) (w : E→Bool) : Prop :=
  ∀ e∈S,w e=b e

theorem orderedFKPrescribedMarks_doesNotRead (S : Finset E) (b : E→Bool) (e : E) (he : e∉S) :
    orderedFKDoesNotRead (orderedFKPrescribedMarks S b) e := by
  intro w c
  unfold orderedFKPrescribedMarks
  constructor <;> intro h j hj
  · have hne : j≠e := fun h'=>he (h' ▸ hj)
    simpa only [Function.update_of_ne hne] using h j hj
  · have hne : j≠e := fun h'=>he (h' ▸ hj)
    simpa only [Function.update_of_ne hne] using h j hj

theorem orderedFKEventMass_mixedMarks_le (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (P : (E→Bool)→Prop) (S : Finset E) (b : E→Bool)
    (hP : ∀ e∈S,orderedFKDoesNotRead P e) :
    orderedFKEventMass s d J (fun w=>P w∧orderedFKPrescribedMarks S b w)≤
      (∏ e∈S,orderedFKPrescribedMarkUpper (J e) (b e))*orderedFKEventMass s d J P := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,one_mul]
    apply le_of_eq
    apply orderedFKEventMass_congr
    intro w; simp [orderedFKPrescribedMarks]
  | insert e S he ih =>
    let A := fun w=>P w∧orderedFKPrescribedMarks S b w
    have hA := orderedFKDoesNotRead_and e (hP e (Finset.mem_insert_self _ _))
      (orderedFKPrescribedMarks_doesNotRead S b e he)
    have hEq := orderedFKEventMass_congr s d J
      (fun w=>P w∧orderedFKPrescribedMarks (insert e S) b w) (fun w=>A w∧w e=b e)
      (fun w=>by simp [A,orderedFKPrescribedMarks,and_left_comm,and_comm])
    rw [hEq,Finset.prod_insert he,mul_assoc]
    exact (orderedFKEventMass_mark_le s d J hJ A e hA (b e)).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj=>hP j (Finset.mem_insert_of_mem hj)))
        (orderedFKPrescribedMarkUpper_nonneg (hJ e) _))

end TFIMCKG
