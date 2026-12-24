module
public import TFIMCKG.OrderedAnnulusProfileDrift

/-! Stopped exploration on nested finite exterior profiles.
Older good-window decisions are determined by the current profile;
the tests may be selected dynamically once that profile is exposed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 600000

variable {E V I : Type*} [Fintype E] [Fintype V]

theorem orderedAnnulus_profile_iteration
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (X : ℕ → Type*) [∀ j, Fintype (X j)]
    (profile : (j : ℕ) → (E → Bool) → X j)
    (pre : ∀ i j : ℕ, i < j → X j → X i)
    (hpre : ∀ i j : ℕ, ∀ h : i < j, ∀ a, pre i j h (profile j a) = profile i a)
    (Old : (j : ℕ) → X j → ℕ) (Good : (j : ℕ) → X j → Prop)
    (Tests : (j : ℕ) → X j → Finset I)
    (B : (j : ℕ) → X j → I → (E → Bool) → Prop)
    (S : (j : ℕ) → X j → I → Finset E)
    (p : ℝ) (hp : p ≤ 1)
    (hT : ∀ j x, Good j x → (Tests j x).card = Old j x-1)
    (hUnread : ∀ j x, Good j x → ∀ i ∈ Tests j x, ∀ e ∈ S j x i,
      orderedFKDoesNotRead (fun ω => profile j ω=x) e)
    (hTrial : ∀ j x, Good j x → ∀ i ∈ Tests j x,
      orderedFKUniformTrial s d J (S j x i) (B j x i) p)
    (hDrop : ∀ j x, Good j x → ∀ ω, profile j ω=x →
      Old (j+1) (profile (j+1) ω) ≤ Old j x-((Tests j x).filter (fun i => B j x i ω)).card)
    (N : ℕ) :
    (∑ ω, if 2 ≤ Old N (profile N ω) then fkFreeBondMarginal s d J ω else 0) ≤
      (∑ j ∈ Finset.range N, ∑ ω, if ¬Good j (profile j ω) then fkFreeBondMarginal s d J ω else 0) +
        (1-p)^N*(∑ ω,fkFreeBondMarginal s d J ω*((Old 0 (profile 0 ω)-1:ℕ):ℝ)) := by
  let W := fkFreeBondMarginal s d J
  let Y (j : ℕ) (a : E → Bool) := Old j (profile j a)-1
  let Γ (j : ℕ) (a : E → Bool) := Good j (profile j a)
  let H (j : ℕ) (x : X j) := ∀ i, ∀ h : i < j, Good i (pre i j h x)
  let Z (j : ℕ) := ∑ ω, if ∀ i < j, Γ i ω then W ω*(Y j ω:ℝ) else 0
  have hPast (j) (a : E → Bool) : H j (profile j a) ↔ ∀ i < j, Γ i a := by
    constructor <;> intro h i hi
    · simpa only [Γ,← hpre i j hi a] using h i hi
    · simpa only [Γ,hpre i j hi a] using h i hi
  have hPast' (j) (a : E → Bool) :
      H j (profile j a) ∧ Good j (profile j a) ↔ ∀ i < j+1, Γ i a := by
    rw [hPast]
    constructor
    · rintro ⟨p,g⟩ i hi
      by_cases he : i=j
      · subst i; exact g
      · exact p i (by omega)
    · intro p
      exact ⟨fun i hi => p i (by omega),p j (by omega)⟩
  have hStep (j) : Z (j+1) ≤ (1-p)*Z j := by
    have h := orderedAnnulus_profile_drift s d J hJ (profile j) (Old j)
      (fun ω => Old (j+1) (profile (j+1) ω)) (H j) (Good j) (Tests j) (B j) (S j) p hp
      (fun x _ => hT j x) (fun x _ => hUnread j x) (fun x _ => hTrial j x) (fun x _ => hDrop j x)
    have hL : (∑ ω, if H j (profile j ω) ∧ Good j (profile j ω) then
        W ω*((Old (j+1) (profile (j+1) ω)-1:ℕ):ℝ) else 0) = Z (j+1) := by
      unfold Z
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hh : ∀ i < j+1, Γ i ω
      · have ht := (hPast' j ω).mpr hh
        rw [if_pos ht,if_pos hh]
      · have ht := mt (hPast' j ω).mp hh
        rw [if_neg ht,if_neg hh]
    have hR : (∑ ω, if H j (profile j ω) then W ω*((Old j (profile j ω)-1:ℕ):ℝ) else 0) = Z j := by
      unfold Z
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hh : H j (profile j ω)
      · rw [if_pos hh,if_pos ((hPast j ω).mp hh)]
      · rw [if_neg hh,if_neg (mt (hPast j ω).mpr hh)]
    have hL' : Z (j+1) = ∑ ω,
      @ite ℝ (H j (profile j ω) ∧ Good j (profile j ω))
        (@instDecidableAnd (H j (profile j ω)) (Good j (profile j ω))
          (Classical.propDecidable _) (Classical.propDecidable _))
        (fkFreeBondMarginal s d J ω*((Old (j+1) (profile (j+1) ω)-1:ℕ):ℝ)) 0 := by
      rw [← hL]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases ha : H j (profile j ω) ∧ Good j (profile j ω) <;> simp [ha,W]
    have hR' : Z j = ∑ ω,
      @ite ℝ (H j (profile j ω)) (Classical.propDecidable _)
        (fkFreeBondMarginal s d J ω*((Old j (profile j ω)-1:ℕ):ℝ)) 0 := by
      rw [← hR]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases ha : H j (profile j ω) <;> simp [ha,W]
    exact hL'.le.trans (h.trans (congrArg (fun t => (1-p)*t) hR'.symm).le)
  have h := orderedAnnulus_stopped_iteration W (fkFreeBondMarginal_nonneg s d J hJ)
    Y Γ p hp Z (fun _ => rfl) hStep N
  have hE (ω : E → Bool) : 1 ≤ Y N ω ↔ 2 ≤ Old N (profile N ω) := by
    dsimp [Y]
    omega
  simpa only [hE,W,Y,Γ] using h

end TFIMCKG
