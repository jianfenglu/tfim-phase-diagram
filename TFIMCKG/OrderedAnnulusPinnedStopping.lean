module
public import TFIMCKG.OrderedAnnulusProfileIteration
public import TFIMCKG.OrderedAnnulusNormalizeStopping

/-! The stopped exploration also works on an arbitrary fixed
positive-mass exterior cylinder that reads none of the tested
fresh bonds. This is a conditional statement for one law, not
a monotonicity shortcut for the two-arm event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 900000
variable {E V I : Type*} [Fintype E] [Fintype V]

theorem orderedAnnulus_profile_iteration_context
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (X : ℕ → Type*) [∀ j, Fintype (X j)]
    (profile : (j : ℕ) → (E → Bool) → X j)
    (pre : ∀ i j : ℕ, i < j → X j → X i)
    (hpre : ∀ i j : ℕ, ∀ h : i < j, ∀ a, pre i j h (profile j a) = profile i a)
    (Old : (j : ℕ) → X j → ℕ) (Good : (j : ℕ) → X j → Prop)
    (Tests : (j : ℕ) → X j → Finset I)
    (B : (j : ℕ) → X j → I → (E → Bool) → Prop)
    (S : (j : ℕ) → X j → I → Finset E)
    (A : (E → Bool) → Prop)
    (p : ℝ) (hp : p ≤ 1)
    (hT : ∀ j x, Good j x → (Tests j x).card = Old j x-1)
    (hUnread : ∀ j x, Good j x → ∀ i ∈ Tests j x, ∀ e ∈ S j x i,
      orderedFKDoesNotRead (fun ω => profile j ω=x) e ∧ orderedFKDoesNotRead A e)
    (hTrial : ∀ j x, Good j x → ∀ i ∈ Tests j x, orderedFKUniformTrial s d J (S j x i) (B j x i) p)
    (hDrop : ∀ j x, Good j x → ∀ ω, A ω → profile j ω=x →
      Old (j+1) (profile (j+1) ω) ≤ Old j x-((Tests j x).filter (fun i => B j x i ω)).card)
    (N : ℕ) :
    orderedFKEventMass s d J (fun ω => A ω ∧ 2≤Old N (profile N ω)) ≤
      (∑ j ∈ Finset.range N, orderedFKEventMass s d J (fun ω => A ω ∧ ¬Good j (profile j ω))) +
        (1-p)^N*(∑ ω, if A ω then fkFreeBondMarginal s d J ω*((Old 0 (profile 0 ω)-1:ℕ):ℝ) else 0) := by
  let X' (j : ℕ) := X j × Bool
  let P' (j : ℕ) (a : E → Bool) : X' j := (profile j a,decide (A a))
  let pre' (i j : ℕ) (h : i<j) (x : X' j) : X' i := (pre i j h x.1,x.2)
  let Old' (j : ℕ) (x : X' j) := if x.2 then Old j x.1 else 1
  let Good' (j : ℕ) (x : X' j) := x.2=true → Good j x.1
  let Tests' (j : ℕ) (x : X' j) := if x.2 then Tests j x.1 else ∅
  let B' (j : ℕ) (x : X' j) := B j x.1
  let S' (j : ℕ) (x : X' j) := S j x.1
  let W := fkFreeBondMarginal s d J
  have hpre' (i j : ℕ) (h : i<j) (a : E → Bool) : pre' i j h (P' j a)=P' i a := by
    exact Prod.ext (hpre i j h a) rfl
  have hT' (j : ℕ) (x : X' j) (hg : Good' j x) : (Tests' j x).card=Old' j x-1 := by
    cases hx : x.2
    · simp [hx,Tests',Old']
    · simpa [hx,Tests',Old'] using hT j x.1 (hg hx)
  have hMem (j : ℕ) (x : X' j) (i : I) (hi : i ∈ Tests' j x) :
      x.2=true ∧ i ∈ Tests j x.1 := by
    cases hx : x.2 <;> simp [hx,Tests'] at hi ⊢
    exact hi
  have hUnread' (j : ℕ) (x : X' j) (hg : Good' j x) (i : I) (hi : i ∈ Tests' j x)
      (e : E) (he : e ∈ S' j x i) : orderedFKDoesNotRead (fun ω => P' j ω=x) e := by
    obtain ⟨ht,hi'⟩ := hMem j x i hi
    obtain ⟨hp,hA⟩ := hUnread j x.1 (hg ht) i hi' e he
    intro a c
    have hEq (q : E → Bool) : P' j q = x ↔ profile j q=x.1 ∧ A q := by
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h,of_decide_eq_true ((congrArg Prod.snd h).trans ht)⟩
      · intro h
        exact Prod.ext h.1 ((decide_eq_true h.2).trans ht.symm)
    exact (hEq _).trans ((and_congr (hp a c) (hA a c)).trans (hEq a).symm)
  have hTrial' (j : ℕ) (x : X' j) (hg : Good' j x) (i : I) (hi : i ∈ Tests' j x) :
      orderedFKUniformTrial s d J (S' j x i) (B' j x i) p := by
    obtain ⟨hx,hi'⟩ := hMem j x i hi
    exact hTrial j x.1 (hg hx) i hi'
  have hDrop' (j : ℕ) (x : X' j) (hg : Good' j x) (a : E → Bool)
      (hx : P' j a=x) : Old' (j+1) (P' (j+1) a) ≤ Old' j x-((Tests' j x).filter (fun i => B' j x i a)).card := by
    have hp' : profile j a=x.1 := congrArg Prod.fst hx
    have hs' : decide (A a) = x.2 := congrArg Prod.snd hx
    by_cases ha : A a
    · have ht : x.2=true := by simpa [ha] using hs'.symm
      simpa [Old',P',ha,ht,Tests',B'] using hDrop j x.1 (hg ht) a ha hp'
    · have ht : x.2=false := by simpa [ha] using hs'.symm
      simp [Old',P',ha,ht,Tests']
  have h := orderedAnnulus_profile_iteration s d J hJ X' P' pre' hpre' Old' Good' Tests' B' S' p hp
    hT' hUnread' hTrial' hDrop' N
  have hTerminal :
      orderedFKEventMass s d J (fun ω => A ω ∧ 2≤Old N (profile N ω)) =
        ∑ ω, if 2≤Old' N (P' N ω) then W ω else 0 := by
    unfold orderedFKEventMass
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : A a <;> by_cases hn : 2≤Old N (profile N a) <;> simp [Old',P',ha,hn,W]
  have hBad (j : ℕ) :
      orderedFKEventMass s d J (fun ω => A ω ∧ ¬Good j (profile j ω)) =
        ∑ ω, @ite ℝ (¬Good' j (P' j ω))
          (@instDecidableNot (Good' j (P' j ω)) (Classical.propDecidable _)) (W ω) 0 := by
    unfold orderedFKEventMass
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : A a <;> by_cases hg : Good j (profile j a) <;> simp [Good',P',ha,hg,W]
  have h0 :
      (∑ ω, if A ω then W ω*((Old 0 (profile 0 ω)-1:ℕ):ℝ) else 0) =
      ∑ ω,W ω*((Old' 0 (P' 0 ω)-1:ℕ):ℝ) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : A a <;> simp [Old',P',ha]
  rw [hTerminal]
  simp_rw [hBad]
  change _ ≤ _+(1-p)^N*(∑ ω, if A ω then W ω*((Old 0 (profile 0 ω)-1:ℕ):ℝ) else 0)
  rw [h0]
  exact h

end TFIMCKG
