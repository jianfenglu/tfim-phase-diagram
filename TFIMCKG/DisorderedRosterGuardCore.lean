module
public import TFIMCKG.DisorderedRosterExecution
/-! Physical local response is required only at sites whose L-ball
and outer collar stay unperturbed. The guarded scheduler is a no-op
outside that region, and the depth-radius invariant makes this guard
inactive on every genuine reachable resampling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

def DisorderedGuardedLocalResponse
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ) (allowed : V→Prop) : Prop :=
  ∀ (S : Finset V) (x : V), allowed x → x∈S → ∀ (f : (V→X)→ℝ),
    (∀ u,|f u|≤1) → disorderedSupported S f →
    ∃ f₀ f₁ : (V→X)→ℝ,
      (∀ u,|f₀ u|≤1) ∧ (∀ u,|f₁ u|≤1) ∧
      disorderedSupported (S.erase x) f₀ ∧ disorderedSupported (S.erase x∪D x) f₁ ∧
      Λ f=((1-p:ℝ):ℂ)*Λ f₀+(p:ℂ)*Λ f₁

def disorderedGuardedTwoBranch (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (a : A) (e : Fin b↪A) (s : DisorderedRosterState A V X)
    (x : V) (hx : s.labels a=some x) (he : ∀ i,s.labels (e i)=none) (hallow : allowed x) :
    {z : DisorderedRosterState A V X × DisorderedRosterState A V X //
      z.1.labels=disorderedRosterErase s.labels a ∧
      z.2.labels=disorderedRosterBurst s.labels a e (D x) ∧
      Λ s.test=((1-p:ℝ):ℂ)*Λ z.1.test+(p:ℂ)*Λ z.2.test} := by
  have hsx := (disorderedmem_materialSupport s.labels x).2 ⟨a,hx⟩
  let h := hLocal (disorderedMaterialSupport s.labels) x hallow hsx s.test s.normalized s.supported
  let f₀ := h.choose
  let f₁ := h.choose_spec.choose
  have hf := h.choose_spec.choose_spec
  have hSupp := disorderedRosterStep_support s.labels a x hx e (D x) (hD x) he f₀ f₁ hf.2.2.1 hf.2.2.2.1
  exact ⟨(⟨_,f₀,hf.1,hSupp.1⟩,⟨_,f₁,hf.2.1,hSupp.2⟩),rfl,rfl,hf.2.2.2.2⟩

def disorderedRosterGuardedScanner (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (coin : Bool) : DisorderedRosterState A V X :=
  match schedule t with
  | none => s
  | some (a,e) =>
    match hx : s.labels a with
    | none => s
    | some x =>
      if he : ∀ i,s.labels (e i)=none then
        if hs : allowed x then
          let z := disorderedGuardedTwoBranch Λ D p allowed hLocal hD a e s x hx he hs
          if coin then z.val.2 else z.val.1
        else s
      else s

theorem disorderedRosterGuardedScanner_noneSchedule (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (h : schedule t=none) (coin : Bool) :
    disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s coin=s := by
  simp [disorderedRosterGuardedScanner,h]

theorem disorderedRosterGuardedScanner_noLabel (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (a : A) (e : Fin b↪A) (h : schedule t=some (a,e)) (hx : s.labels a=none) (coin : Bool) :
    disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s coin=s := by
  simp only [disorderedRosterGuardedScanner,h]
  split
  · rfl
  · rename_i y hy
    have hh := hx.symm.trans hy
    contradiction

theorem disorderedRosterGuardedScanner_someLabel (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (a : A) (e : Fin b↪A) (h : schedule t=some (a,e)) (x : V)
    (hx : s.labels a=some x) (coin : Bool) :
    disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s coin=
      if he : ∀ i,s.labels (e i)=none then
        if ha : allowed x then
          let z := disorderedGuardedTwoBranch Λ D p allowed hLocal hD a e s x hx he ha
          if coin then z.val.2 else z.val.1
        else s
      else s := by
  simp only [disorderedRosterGuardedScanner,h]
  split
  · rename_i hy
    exact (Option.some_ne_none _ (hx.symm.trans hy)).elim
  · rename_i y hy
    have he := Option.some.inj (hx.symm.trans hy)
    subst y
    rfl

theorem disorderedRosterGuardedScanner_exact (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X) :
    Λ s.test =
      ((1-p:ℝ):ℂ)*Λ (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s false).test +
        (p:ℂ)*Λ (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s true).test := by
  have hId : Λ s.test=((1-p:ℝ):ℂ)*Λ s.test +(p:ℂ)*Λ s.test := by push_cast;ring
  cases hs : schedule t with
  | none =>
    rw [disorderedRosterGuardedScanner_noneSchedule Λ D p allowed hLocal hD schedule t s hs,disorderedRosterGuardedScanner_noneSchedule Λ D p allowed hLocal hD schedule t s hs];exact hId
  | some v =>
    obtain ⟨a,e⟩ := v
    cases hx : s.labels a with
    | none =>
      rw [disorderedRosterGuardedScanner_noLabel Λ D p allowed hLocal hD schedule t s a e hs hx,disorderedRosterGuardedScanner_noLabel Λ D p allowed hLocal hD schedule t s a e hs hx];exact hId
    | some x =>
      simp only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx]
      by_cases he : ∀ i,s.labels (e i)=none
      · by_cases ha : allowed x
        · simp only [dite_eq_left he,dite_eq_left ha,Bool.false_eq_true,ite_false,ite_true]
          exact (disorderedGuardedTwoBranch Λ D p allowed hLocal hD a e s x hx he ha).2.2.2
        · simp only [dite_eq_left he,dite_eq_right ha]
          exact hId
      · simp only [dite_eq_right he]
        exact hId
end TFIMCKG
