module
public import TFIMCKG.DisorderedRosterStep
public import TFIMCKG.DisorderedCoinComplexExecution
/-! A literal finite adaptive resampling sweep. Every state stores
the actual observable and current material labels. The one-site
splitting contract is precisely the complex Gibbs resampling identity
and observable support/size from the previous modules. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

structure DisorderedRosterState (A V X : Type*) [Fintype A] [DecidableEq V] where
  labels : A→Option V
  test : (V→X)→ℝ
  normalized : ∀ u, |test u|≤1
  supported : disorderedSupported (disorderedMaterialSupport labels) test

def DisorderedLocalResponse (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ) : Prop :=
  ∀ (S : Finset V) (x : V), x∈S → ∀ (f : (V→X)→ℝ),
    (∀ u,|f u|≤1) → disorderedSupported S f →
    ∃ f₀ f₁ : (V→X)→ℝ,
      (∀ u,|f₀ u|≤1) ∧ (∀ u,|f₁ u|≤1) ∧
      disorderedSupported (S.erase x) f₀ ∧ disorderedSupported (S.erase x∪D x) f₁ ∧
      Λ f=((1-p:ℝ):ℂ)*Λ f₀+(p:ℂ)*Λ f₁

def disorderedRosterTwoBranch (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (a : A) (e : Fin b↪A) (s : DisorderedRosterState A V X)
    (x : V) (hx : s.labels a=some x) (he : ∀ i,s.labels (e i)=none) :
    {z : DisorderedRosterState A V X × DisorderedRosterState A V X //
      z.1.labels=disorderedRosterErase s.labels a ∧
      z.2.labels=disorderedRosterBurst s.labels a e (D x) ∧
      Λ s.test=((1-p:ℝ):ℂ)*Λ z.1.test+(p:ℂ)*Λ z.2.test} := by
  have hsx := (disorderedmem_materialSupport s.labels x).2 ⟨a,hx⟩
  let h := hLocal (disorderedMaterialSupport s.labels) x hsx s.test s.normalized s.supported
  let f₀ := h.choose
  let f₁ := h.choose_spec.choose
  have hf := h.choose_spec.choose_spec
  have hSupp := disorderedRosterStep_support s.labels a x hx e (D x) (hD x) he f₀ f₁ hf.2.2.1 hf.2.2.2.1
  exact ⟨(⟨_,f₀,hf.1,hSupp.1⟩,⟨_,f₁,hf.2.1,hSupp.2⟩),rfl,rfl,hf.2.2.2.2⟩

def disorderedRosterScanner (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (coin : Bool) : DisorderedRosterState A V X :=
  match schedule t with
  | none => s
  | some (a,e) =>
    match hx : s.labels a with
    | none => s
    | some x =>
      if he : ∀ i,s.labels (e i)=none then
        let z := disorderedRosterTwoBranch Λ D p hLocal hD a e s x hx he
        if coin then z.val.2 else z.val.1
      else s

theorem disorderedRosterScanner_noneSchedule (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (h : schedule t=none) (coin : Bool) :
    disorderedRosterScanner Λ D p hLocal hD schedule t s coin=s := by
  simp [disorderedRosterScanner,h]

theorem disorderedRosterScanner_noLabel (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (a : A) (e : Fin b↪A) (h : schedule t=some (a,e)) (hx : s.labels a=none) (coin : Bool) :
    disorderedRosterScanner Λ D p hLocal hD schedule t s coin=s := by
  simp only [disorderedRosterScanner,h]
  split
  · rfl
  · rename_i y hy
    have hh := hx.symm.trans hy
    contradiction

theorem disorderedRosterScanner_someLabel (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (a : A) (e : Fin b↪A) (h : schedule t=some (a,e)) (x : V)
    (hx : s.labels a=some x) (coin : Bool) :
    disorderedRosterScanner Λ D p hLocal hD schedule t s coin=
      if he : ∀ i,s.labels (e i)=none then
        let z := disorderedRosterTwoBranch Λ D p hLocal hD a e s x hx he
        if coin then z.val.2 else z.val.1
      else s := by
  simp only [disorderedRosterScanner,h]
  split
  · rename_i hy
    exact (Option.some_ne_none _ (hx.symm.trans hy)).elim
  · rename_i y hy
    have he := Option.some.inj (hx.symm.trans hy)
    subst y
    rfl

theorem disorderedRosterScanner_exact (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X) :
    Λ s.test =
      ((1-p:ℝ):ℂ)*Λ (disorderedRosterScanner Λ D p hLocal hD schedule t s false).test +
        (p:ℂ)*Λ (disorderedRosterScanner Λ D p hLocal hD schedule t s true).test := by
  have hId : Λ s.test=((1-p:ℝ):ℂ)*Λ s.test +(p:ℂ)*Λ s.test := by push_cast;ring
  cases hs : schedule t with
  | none =>
    rw [disorderedRosterScanner_noneSchedule Λ D p hLocal hD schedule t s hs,disorderedRosterScanner_noneSchedule Λ D p hLocal hD schedule t s hs];exact hId
  | some v =>
    obtain ⟨a,e⟩ := v
    cases hx : s.labels a with
    | none =>
      rw [disorderedRosterScanner_noLabel Λ D p hLocal hD schedule t s a e hs hx,disorderedRosterScanner_noLabel Λ D p hLocal hD schedule t s a e hs hx];exact hId
    | some x =>
      simp only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hs x hx]
      by_cases he : ∀ i,s.labels (e i)=none
      · simp only [dite_eq_left he,Bool.false_eq_true,ite_false,ite_true]
        exact
          (disorderedRosterTwoBranch Λ D p hLocal hD a e s x hx he).2.2.2
      · simp only [dite_eq_right he]
        exact hId
end TFIMCKG
