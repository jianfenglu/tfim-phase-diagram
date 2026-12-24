module
public import TFIMCKG.FiniteFKEdgeEnergy

/-! Uniform conditional finite energy on the actual finite Trotter
FK law. Conditioning is allowed on an arbitrary event that does not
inspect the tested bond. All statements retain the exact mass, so zero
conditional-probability cases require no conventions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E]

def orderedFKEventMass (s d : E → V) (J : E → ℝ) (A : (E → Bool) → Prop) : ℝ :=
  ∑ w, if A w then fkFreeBondMarginal s d J w else 0

def orderedFKOpenLower (J : ℝ) : ℝ :=
  (1 - Real.exp (-2*J)) / (1 + Real.exp (-2*J))

def orderedFKDoesNotRead (A : (E → Bool) → Prop) (e : E) : Prop :=
  ∀ a b, A (Function.update a e b) ↔ A a

theorem orderedFKEventMass_nonneg (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) :
    0 ≤ orderedFKEventMass s d J P :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact fkFreeBondMarginal_nonneg s d J hJ a
    · exact le_rfl

theorem orderedFKEventMass_mono (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {P Q : (E → Bool) → Prop}
    (hle : ∀ w, P w → Q w) :
    orderedFKEventMass s d J P ≤ orderedFKEventMass s d J Q := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : P a
  · simp [ha,hle _ ha]
  · by_cases hb : Q a <;> simp [ha,hb,fkFreeBondMarginal_nonneg s d J hJ a]

theorem orderedFKEventMass_congr (s d : E → V) (J : E → ℝ)
    (P Q : (E → Bool) → Prop) (h : ∀ a, P a ↔ Q a) :
    orderedFKEventMass s d J P = orderedFKEventMass s d J Q := by
  exact congrArg (orderedFKEventMass s d J) (funext fun a => propext (h a))

theorem orderedFKEventMass_split (s d : E → V) (J : E → ℝ)
    (P Q : (E → Bool) → Prop) :
    orderedFKEventMass s d J P =
      orderedFKEventMass s d J (fun a => P a ∧ Q a) +
      orderedFKEventMass s d J (fun a => P a ∧ ¬ Q a) := by
  unfold orderedFKEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq]

private theorem orderedFKBondWeight_switch (J : E → ℝ)
    (w : E → Bool) (e : E) (he : w e = false) :
    Real.exp (-2*J e)*fkBondWeight J (Function.update w e true) =
    (1 - Real.exp (-2*J e))*fkBondWeight J w := by
  let L (j : E) := if w j then 1 - Real.exp (-2*J j) else Real.exp (-2*J j)
  let R (j : E) := if Function.update w e true j then 1 - Real.exp (-2*J j) else Real.exp (-2*J j)
  have h : ∏ j ∈ (Finset.univ : Finset E).erase e, R j =
    ∏ j ∈ (Finset.univ : Finset E).erase e, L j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [L,R,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change Real.exp (-2*J e)*(∏ j, R j) = (1 - Real.exp (-2*J e))*(∏ j, L j)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e),← Finset.prod_erase_mul _ _ (Finset.mem_univ e),h]
  simp [L,R,he]
  ring

/-- The upper half of finite energy. An open bond never creates more
compatible colors than the identical configuration with that bond closed. -/
theorem orderedFKMarginal_switch_upper (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (a : E → Bool) (e : E) (ha : a e = false) :
    Real.exp (-2*J e)*fkFreeBondMarginal s d J (Function.update a e true) ≤
      (1 - Real.exp (-2*J e))*fkFreeBondMarginal s d J a := by
  unfold fkFreeBondMarginal
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases ho : fkColorCompatible s d (Function.update a e true) z
  · have hc : fkColorCompatible s d a z := by
      intro f hf
      apply ho f
      by_cases h : f=e
      · subst f; simp
      · simpa only [Function.update_of_ne h] using hf
    simpa only [fkJointWeight,ho,hc,ite_true] using (orderedFKBondWeight_switch J a e ha).le
  · have ht : 0 ≤ 1 - Real.exp (-2*J e) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hJ e]))
    have hz : 0 ≤ fkJointWeight s d J a z := by
      unfold fkJointWeight
      split_ifs
      · exact fkBondWeight_nonneg J hJ a
      · exact le_rfl
    simpa only [fkJointWeight,ho,ite_false,mul_zero] using mul_nonneg ht hz

theorem orderedFKConditionalEnergy_pair (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (e : E)
    (hP : orderedFKDoesNotRead P e) :
    let F := orderedFKEventMass s d J (fun a => P a ∧ a e = false)
    let T := orderedFKEventMass s d J (fun a => P a ∧ a e = true)
    let t := Real.exp (-2*J e)
    (1-t)*F ≤ 2*t*T ∧ t*T ≤ (1-t)*F := by
  dsimp only
  let μ := fkFreeBondMarginal s d J
  let F (a : E → Bool) := if P a ∧ a e = false then μ a else 0
  let T (a : E → Bool) := if P a ∧ a e = true then μ a else 0
  let τ := Real.exp (-2*J e)
  let flip (a : E → Bool) : E → Bool := Function.update a e (!a e)
  have hi : Function.Involutive flip := by
    intro a
    funext f
    by_cases h : f=e
    · subst f; simp [flip]
    · simp [flip,Function.update_of_ne h]
  let φ : (E → Bool) ≃ (E → Bool) := hi.toPerm
  have hflip (a : E → Bool) : P (φ a) ↔ P a := hP a _
  have h1 (a : E → Bool) : (1-τ)*F a ≤ 2*τ*T (φ a) := by
    by_cases hp : P a
    · cases he : a e
      · have hf : φ a = Function.update a e true := by change Function.update a e (!a e) = _; simp [he]
        have hp' := (hP a true).mpr hp
        simp [F,T,hp,hp',he,hf]
        exact fkFreeBondMarginal_open_ge s d J hJ a e he
      · have he' : (φ a) e = false := by change Function.update a e (!a e) e = _; simp [he]
        simp [F,T,he,he']
    · have hp' := (hflip a).not.mpr hp
      simp [F,T,hp,hp']
  have h2 (a : E → Bool) : τ*T (φ a) ≤ (1-τ)*F a := by
    by_cases hp : P a
    · cases he : a e
      · have hf : φ a = Function.update a e true := by change Function.update a e (!a e) = _; simp [he]
        have hp' := (hP a true).mpr hp
        simp [F,T,hp,hp',he,hf]
        exact orderedFKMarginal_switch_upper s d J hJ a e he
      · have he' : (φ a) e = false := by change Function.update a e (!a e) e = _; simp [he]
        simp [F,T,he,he']
    · have hp' := (hflip a).not.mpr hp
      simp [F,T,hp,hp']
  have hs₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (E → Bool))) (fun a _ => h1 a)
  have hs₂ := Finset.sum_le_sum (s := (Finset.univ : Finset (E → Bool))) (fun a _ => h2 a)
  rw [← Finset.mul_sum,← Finset.mul_sum,φ.sum_comp T] at hs₁ hs₂
  have hF : orderedFKEventMass s d J (fun a => P a ∧ a e = false) = ∑ a, F a := by
    unfold orderedFKEventMass F
    apply Finset.sum_congr (by ext a; simp)
    intro a _
    by_cases h : P a ∧ a e = false <;> simp [h,μ]
  have hT : orderedFKEventMass s d J (fun a => P a ∧ a e = true) = ∑ a, T a := by
    unfold orderedFKEventMass T
    apply Finset.sum_congr (by ext a; simp)
    intro a _
    by_cases h : P a ∧ a e = true <;> simp [h,μ]
  rw [hF,hT]
  exact ⟨hs₁,hs₂⟩

/-- The conditional one-bond opening bound, without division by the
conditional event mass. -/
theorem orderedFKEventMass_open_ge (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (e : E)
    (hP : orderedFKDoesNotRead P e) :
    orderedFKOpenLower (J e) * orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun a => P a ∧ a e = true) := by
  have E := (orderedFKConditionalEnergy_pair s d J hJ P e hP).1
  have hs := orderedFKEventMass_split s d J P (fun a => a e = true)
  rw [orderedFKEventMass_congr s d J (fun a => P a ∧ ¬a e = true)
    (fun a => P a ∧ a e = false) (fun a => by cases a e <;> simp)] at hs
  rw [orderedFKOpenLower,div_mul_eq_mul_div,div_le_iff₀ (show 0 < 1+Real.exp (-2*J e) by positivity),hs]
  linarith only [E]

/-- The conditional lower bound for leaving a bond closed. -/
theorem orderedFKEventMass_closed_ge (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (e : E)
    (hP : orderedFKDoesNotRead P e) :
    Real.exp (-2*J e) * orderedFKEventMass s d J P ≤
      orderedFKEventMass s d J (fun a => P a ∧ a e = false) := by
  have E := (orderedFKConditionalEnergy_pair s d J hJ P e hP).2
  have hs := orderedFKEventMass_split s d J P (fun a => a e = true)
  rw [orderedFKEventMass_congr s d J (fun a => P a ∧ ¬a e = true)
    (fun a => P a ∧ a e = false) (fun a => by cases a e <;> simp)] at hs
  rw [hs]
  linarith only [E]

theorem orderedFKEventMass_closed_le (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : (E → Bool) → Prop) (e : E)
    (hP : orderedFKDoesNotRead P e) :
    orderedFKEventMass s d J (fun a => P a ∧ a e = false) ≤
      (1-orderedFKOpenLower (J e))*orderedFKEventMass s d J P := by
  have E := orderedFKEventMass_open_ge s d J hJ P e hP
  have hs := orderedFKEventMass_split s d J P (fun a => a e = true)
  rw [orderedFKEventMass_congr s d J (fun a => P a ∧ ¬a e = true)
    (fun a => P a ∧ a e = false) (fun a => by cases a e <;> simp)] at hs
  linarith only [E,hs]

end TFIMCKG
