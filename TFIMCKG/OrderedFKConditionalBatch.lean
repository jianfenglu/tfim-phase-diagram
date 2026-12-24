module
public import TFIMCKG.OrderedFKConditionalEnergy

/-! Sequential finite energy for an arbitrary finite collection of
fresh bonds. In particular no independence of FK edges is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

def orderedFKAllValue (S : Finset E) (b : Bool) (w : E → Bool) : Prop :=
  ∀ e ∈ S, w e = b

def orderedFKSomeOpen (S : Finset E) (w : E → Bool) : Prop :=
  ∃ e ∈ S, w e = true

omit [Fintype V] [Fintype E] in
theorem orderedFKDoesNotRead_allValue (S : Finset E) (b : Bool) (e : E)
    (h : e ∉ S) : orderedFKDoesNotRead (orderedFKAllValue S b) e := by
  intro a c
  unfold orderedFKAllValue
  constructor <;> intro hA j hj
  · have hh : j ≠ e := fun q => h (q ▸ hj)
    simpa only [Function.update_of_ne hh] using hA j hj
  · have hh : j ≠ e := fun q => h (q ▸ hj)
    simpa only [Function.update_of_ne hh] using hA j hj

omit [Fintype V] [Fintype E] in
theorem orderedFKDoesNotRead_and {P Q : (E → Bool) → Prop} (e : E)
    (hP : orderedFKDoesNotRead P e) (hQ : orderedFKDoesNotRead Q e) :
    orderedFKDoesNotRead (fun w => P w ∧ Q w) e :=
  fun w b => (hP w b).and (hQ w b)

omit [Fintype V] [Fintype E] in
theorem orderedFKDoesNotRead_not {P : (E → Bool) → Prop} (e : E)
    (hP : orderedFKDoesNotRead P e) :
    orderedFKDoesNotRead (fun w => ¬P w) e := fun w b => (hP w b).not

omit [Fintype V] [Fintype E] in
theorem orderedFKDoesNotRead_someOpen (S : Finset E) (e : E) (he : e ∉ S) :
    orderedFKDoesNotRead (orderedFKSomeOpen S) e := by
  intro w b
  constructor <;> rintro ⟨j,hj,hw⟩
  · have hn : j ≠ e := fun h => he (h ▸ hj)
    exact ⟨j,hj,by simpa only [Function.update_of_ne hn] using hw⟩
  · have hn : j ≠ e := fun h => he (h ▸ hj)
    exact ⟨j,hj,by simpa only [Function.update_of_ne hn] using hw⟩

/-- Aggregate arbitrary nonnegative one-edge lower and upper bounds;
the condition on the new edges is exposed only through prior tests. -/
theorem orderedFKEventMass_allValue_bounds (s d : E → V) (J : E → ℝ)
    (P : (E → Bool) → Prop) (S : Finset E) (b : Bool)
    (hP : ∀ e ∈ S, orderedFKDoesNotRead P e)
    (l u : E → ℝ) (hl : ∀ e ∈ S, 0 ≤ l e) (hu : ∀ e ∈ S, 0 ≤ u e)
    (hOne : ∀ e ∈ S, ∀ A, orderedFKDoesNotRead A e →
      l e * orderedFKEventMass s d J A ≤ orderedFKEventMass s d J (fun w => A w ∧ w e = b) ∧
      orderedFKEventMass s d J (fun w => A w ∧ w e = b) ≤ u e * orderedFKEventMass s d J A) :
    ((∏ e ∈ S, l e) * orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue S b w)) ∧
    (orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue S b w) ≤
      (∏ e ∈ S, u e) * orderedFKEventMass s d J P) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [orderedFKEventMass_congr s d J (fun w => P w ∧ orderedFKAllValue ∅ b w) P
      (by intro w; simp [orderedFKAllValue]),Finset.prod_empty,Finset.prod_empty,one_mul]
    exact ⟨le_rfl,le_rfl⟩
  | insert e S he ih =>
    let A := fun w => P w ∧ orderedFKAllValue S b w
    have hA := orderedFKDoesNotRead_and e (hP e (Finset.mem_insert_self _ _))
      (orderedFKDoesNotRead_allValue S b e he)
    have hI := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
      (fun x hx => hl x (Finset.mem_insert_of_mem hx)) (fun x hx => hu x (Finset.mem_insert_of_mem hx))
      (fun x hx => hOne x (Finset.mem_insert_of_mem hx))
    have he' := hOne e (Finset.mem_insert_self _ _) A hA
    have hEq : orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue (insert e S) b w) =
        orderedFKEventMass s d J (fun w => A w ∧ w e = b) :=
      orderedFKEventMass_congr s d J _ _ (fun w => by simp [A,orderedFKAllValue,and_left_comm,and_comm])
    rw [hEq,Finset.prod_insert he,Finset.prod_insert he,mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left hI.1 (hl e (Finset.mem_insert_self _ _))).trans he'.1,
      he'.2.trans (mul_le_mul_of_nonneg_left hI.2 (hu e (Finset.mem_insert_self _ _)))⟩

omit [Fintype V] [Fintype E] in
theorem orderedFKOpenLower_mem_Icc (J : ℝ) (hJ : 0 ≤ J) : orderedFKOpenLower J ∈ Set.Icc 0 1 := by
  unfold orderedFKOpenLower
  have h : 0 ≤ Real.exp (-2*J) := (Real.exp_pos _).le
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

theorem orderedFKEventMass_allOpen_ge (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (S : Finset E)
    (hP : ∀ e ∈ S, orderedFKDoesNotRead P e) :
    (∏ e ∈ S, orderedFKOpenLower (J e)) * orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue S true w) :=
  (orderedFKEventMass_allValue_bounds s d J P S true hP (fun e => orderedFKOpenLower (J e)) (fun _ => 1)
    (fun e _ => (orderedFKOpenLower_mem_Icc (J e) (hJ e)).1) (fun _ _ => zero_le_one)
    (fun e _ A hA => ⟨orderedFKEventMass_open_ge s d J hJ A e hA, by
      rw [one_mul]; exact orderedFKEventMass_mono s d J hJ (fun _ h => h.1)⟩)).1

theorem orderedFKEventMass_allClosed_bounds (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (S : Finset E)
    (hP : ∀ e ∈ S, orderedFKDoesNotRead P e) :
    (Real.exp (-2 * ∑ e ∈ S,J e) * orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue S false w)) ∧
    (orderedFKEventMass s d J (fun w => P w ∧ orderedFKAllValue S false w) ≤
      (∏ e ∈ S, (1-orderedFKOpenLower (J e)))*orderedFKEventMass s d J P) := by
  rw [Finset.mul_sum,Real.exp_sum]
  exact orderedFKEventMass_allValue_bounds s d J P S false hP (fun e => Real.exp (-2*J e))
    (fun e => 1-orderedFKOpenLower (J e)) (fun e _ => (Real.exp_pos _).le)
    (fun e _ => sub_nonneg.mpr (orderedFKOpenLower_mem_Icc (J e) (hJ e)).2)
    (fun e _ A hA => ⟨orderedFKEventMass_closed_ge s d J hJ A e hA,
      orderedFKEventMass_closed_le s d J hJ A e hA⟩)

omit [Fintype V] [Fintype E] in
theorem orderedFKOpenLower_ge_exp (J : ℝ) (_hJ : 0 ≤ J) :
    1 - Real.exp (-J) ≤ orderedFKOpenLower J := by
  unfold orderedFKOpenLower
  rw [le_div_iff₀ (show 0 < 1+Real.exp (-2*J) by positivity)]
  have h : Real.exp (-2*J) = Real.exp (-J)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [h]
  have hP : 0 ≤ Real.exp (-J) * (1-Real.exp (-J))^2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  nlinarith only [hP]

/-- At least one open bond in a fresh family. For a physical Trotter
bridge time interval the exponent is exactly coupling times the mesh
length, with no factor that vanishes as the time mesh is refined. -/
theorem orderedFKEventMass_someOpen_ge (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (S : Finset E)
    (hP : ∀ e ∈ S, orderedFKDoesNotRead P e) :
    (1-Real.exp (- ∑ e ∈ S,J e))*orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun w => P w ∧ orderedFKSomeOpen S w) := by
  have hs := (orderedFKEventMass_allClosed_bounds s d J hJ P S hP).2
  have hprod : (∏ e ∈ S, (1-orderedFKOpenLower (J e))) ≤ Real.exp (- ∑ e ∈ S,J e) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro e _
      exact sub_nonneg.mpr (orderedFKOpenLower_mem_Icc (J e) (hJ e)).2
    · intro e _
      linarith [orderedFKOpenLower_ge_exp (J e) (hJ e)]
  have hsplit := orderedFKEventMass_split s d J P (orderedFKSomeOpen S)
  have hCompl (w : E → Bool) : (¬orderedFKSomeOpen S w) ↔ orderedFKAllValue S false w := by
    constructor
    · intro h e he
      exact Bool.eq_false_of_ne_true (fun hx => h ⟨e,he,hx⟩)
    · rintro h ⟨e,he,ho⟩
      rw [h e he] at ho
      cases ho
  rw [orderedFKEventMass_congr s d J _ _ (fun w => (Iff.rfl : P w ↔ P w).and (hCompl w))] at hsplit
  have hh := hs.trans (mul_le_mul_of_nonneg_right hprod (orderedFKEventMass_nonneg s d J hJ P))
  linarith only [hh,hsplit]

end TFIMCKG
