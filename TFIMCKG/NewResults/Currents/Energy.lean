module

public import TFIMCKG.NewResults.Currents.Support
public import TFIMCKG.OrderedFKConditionalEnergy
public import TFIMCKG.OrderedFiniteContourPeierls
public import TFIMCKG.NewResults.Slab.Color

/-!
# Conditional opening in the support of two replicas

I.2.1, p. 108, L4548–4552. The odd set stays fixed. A remaining
mark can merge at most two components. The one-bond estimate holds
against every test which does not read that mark.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {E V Ω : Type} [Fintype Ω] [Fintype E] [Fintype V]

theorem orderedMeasuredEventMass_split (μ : Ω → ℝ) (A B : Ω → Prop) :
    orderedMeasuredEventMass μ A = orderedMeasuredEventMass μ (fun x => A x ∧ B x) +
      orderedMeasuredEventMass μ (fun x => A x ∧ ¬B x) := by
  simp only [orderedMeasuredEventMass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : B x <;> simp [h]

/-- Opening lower bound under tests on the other edges. -/
def BondFloor (μ : (E → Bool) → ℝ) (e : E) (p : ℝ) : Prop :=
  ∀ A, orderedFKDoesNotRead A e →
    p * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun ω => A ω ∧ ω e = true)

theorem BondFloor.closed {μ : (E → Bool) → ℝ} {e : E} {p : ℝ}
    (hp : BondFloor μ e p) (A : (E → Bool) → Prop) (ha : orderedFKDoesNotRead A e) :
    orderedMeasuredEventMass μ (fun ω => A ω ∧ ω e = false) ≤
      (1-p) * orderedMeasuredEventMass μ A := by
  have h := orderedMeasuredEventMass_split μ A (fun ω => ω e = true)
  simp only [Bool.not_eq_true] at h
  linarith only [hp A ha,h]

private theorem supportWeight_ratios (s d : E → V) (J : E → ℝ) (Q ω : E → Bool)
    (e : E) (he : ω e = false) :
    (Real.cosh (2*J e)-1) * supportWeight s d J Q ω ≤
      2 * supportWeight s d J Q (Function.update ω e true) := by
  let w (b : E → Bool) (i : E) := if b i then Real.cosh (2 * J i) - 1 else 1
  let B := Function.update ω e true
  let k (b) := Fintype.card (Quotient (fkClusterSetoid s d (Q ⊔ b)))
  have hk : k ω ≤ k B + 1 := by
    have hx : Q ⊔ B = Function.update (Q ⊔ ω) e true := by
      funext i
      by_cases h : i = e
      · subst i
        simp [B]
      · simp [B,Function.update_of_ne h]
    unfold k
    rw [hx]
    exact fkClusterCount_open_ge _ _
  have hw : (∏ i, w B i) = (Real.cosh (2*J e)-1) * (∏ i, w ω i) := by
    have hw' : (∏ i ∈ Finset.univ.erase e, w B i) = ∏ i ∈ Finset.univ.erase e, w ω i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [w,B,Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ (w ω) (Finset.mem_univ e),hw']
    simp [w,B,he]
  have hn : 0 ≤ ∏ i, w B i := by
    refine Finset.prod_nonneg fun i _ => ?_
    unfold w
    split
    · exact sub_nonneg.mpr (Real.one_le_cosh _)
    · exact zero_le_one
  change _ * (2 ^ k ω * ∏ i, w ω i) ≤ 2 * (2 ^ k B * ∏ i, w B i)
  rw [mul_left_comm,← hw,← mul_assoc, mul_comm (2:ℝ) (2 ^ k B),← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hn

theorem supportWeight_bondFloor (s d : E → V) (J : E → ℝ) (Q : E → Bool) (e : E) :
    BondFloor (supportWeight s d J Q) e
      ((Real.cosh (2*J e)-1) / (Real.cosh (2*J e)+1)) := by
  intro A ha
  let μ := supportWeight s d J Q
  let flip (ω : E → Bool) := Function.update ω e (!ω e)
  have hf : Function.Involutive flip := by
    intro a
    funext i
    by_cases h : i = e
    · subst i
      simp [flip]
    · simp [flip,Function.update_of_ne h]
  let φ := hf.toPerm flip
  let f (a : E → Bool) := @ite ℝ (A a ∧ a e = true) (Classical.propDecidable _) (μ a) 0
  have he (a : E → Bool) :
      (Real.cosh (2*J e)-1) * (@ite ℝ (A a ∧ ¬a e = true) (Classical.propDecidable _) (μ a) 0) ≤ 2 * f (φ a) := by
    by_cases h : A a ∧ ¬a e = true
    · have hx : a e = false := by simpa only [Bool.not_eq_true] using h.2
      have hy : φ a = Function.update a e true := by
        change flip a = _
        simp [flip,hx]
      have hu : A (Function.update a e true) := (ha a true).mpr h.1
      rw [ite_eq_left h, hy]
      simp [f,hu]
      exact supportWeight_ratios s d J Q a e hx
    · rw [ite_eq_right h, mul_zero]
      apply mul_nonneg (by norm_num)
      dsimp only [f]
      split
      · exact supportWeight_nonneg _ _ _ _ _
      · exact le_rfl
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  rw [← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp φ f] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos (Real.cosh_pos _) zero_lt_one),
    orderedMeasuredEventMass_split _ A (fun ω => ω e = true)]
  have h' : (Real.cosh (2*J e)-1) *
      orderedMeasuredEventMass μ (fun a => A a ∧ ¬a e = true) ≤
      2 * orderedMeasuredEventMass μ (fun a => A a ∧ a e = true) := by
    simpa only [f,orderedMeasuredEventMass] using h
  dsimp only [μ] at h'
  linarith only [h']

theorem supportWeight_temporal_floor (s d : E → V) (J : E → ℝ) (Q : E → Bool) (e : E)
    {δ : ℝ} (hδ : 0 < δ) (he : J e = trotterTemporalIsing δ) :
    BondFloor (supportWeight s d J Q) e (Real.exp (-4*δ)) := by
  suffices (Real.cosh (2*J e)-1) / (Real.cosh (2*J e)+1) = Real.exp (-4*δ) from
    this ▸ supportWeight_bondFloor s d J Q e
  let c := Real.cosh (2*J e)
  have hc : 0 < c := Real.cosh_pos _
  have hi : c⁻¹ = Real.tanh (2*δ) := by
    unfold c
    rw [he,inv_cosh_two_mul_trotterTemporalIsing hδ]
  have hr : 1 - c⁻¹ = Real.exp (-4*δ) * (1+c⁻¹) := by
    rw [hi,Real.tanh_eq]
    have h₀ : Real.exp (-(δ*4)) * Real.exp (2*δ) = Real.exp (-(2*δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp
    linarith only [h₀]
  change (c-1)/(c+1) = _
  rw [div_eq_iff (by positivity : c+1 ≠ 0)]
  field_simp at hr
  simpa only [neg_mul] using hr

end TFIMCKG
