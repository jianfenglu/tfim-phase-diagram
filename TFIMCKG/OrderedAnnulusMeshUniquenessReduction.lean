module
public import TFIMCKG.OrderedAnnulusAmbientMeasured
public import TFIMCKG.OrderedAnnulusTerminalUniqueness
public import TFIMCKG.OrderedAnnulusUniquenessLimit

/-! Finite ambient-box stopping reduction for two-arm uniqueness.
The finite graph is fixed throughout; only the exposed outer
region changes. This theorem lists the exact per-profile test
obligations, without claiming their statistical calibration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

variable {E V I : Type*} [Fintype E] [Fintype V]

def orderedAnnulusStageCount (s d : E → V) (R : V → Prop)
    (Source Front : V → Prop) (a : orderedAnnulusRegionalEdges s d R → Bool) : ℕ :=
  (orderedAnnulusActiveLabels s d (orderedAnnulusDecodeProfile s d R a) Source Front).card

theorem orderedAnnulus_mesh_from_profile_tests
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (Radius : V → ℕ) (j₀ width : ℕ) (Source : V → Prop) (Front : ℕ → V → Prop)
    (X : ℕ → Type*) [∀ i, Fintype (X i)]
    (e : ∀ i, (orderedAnnulusRegionalEdges s d (orderedAnnulusOuterStage Radius j₀ width i) → Bool) ≃ X i)
    (Good : (i : ℕ) → X i → Prop)
    (Tests : (i : ℕ) → X i → Finset I)
    (B : (i : ℕ) → X i → I → (E → Bool) → Prop)
    (S : (i : ℕ) → X i → I → Finset E)
    (p : ℝ) (hp : p ≤ 1) (N : ℕ)
    (hT : ∀ i x, Good i x → (Tests i x).card =
      orderedAnnulusStageCount s d (orderedAnnulusOuterStage Radius j₀ width i) Source (Front i) ((e i).symm x)-1)
    (hFresh : ∀ i x, Good i x → ∀ k ∈ Tests i x, ∀ f ∈ S i x k,
      ¬(orderedAnnulusOuterStage Radius j₀ width i (s f) ∧ orderedAnnulusOuterStage Radius j₀ width i (d f)))
    (hTrial : ∀ i x, Good i x → ∀ k ∈ Tests i x,
      orderedFKUniformTrial s d J (S i x k) (B i x k) p)
    (hDrop : ∀ i x, Good i x → ∀ a,
      e i (orderedAnnulusRegionalProfile s d (orderedAnnulusOuterStage Radius j₀ width i) a)=x →
      (orderedAnnulusActiveLabels s d
        (orderedAnnulusRegionMask s d (orderedAnnulusOuterStage Radius j₀ width (i+1)) a) Source (Front (i+1))).card ≤
      orderedAnnulusStageCount s d (orderedAnnulusOuterStage Radius j₀ width i) Source (Front i) ((e i).symm x)-
        ((Tests i x).filter (fun k => B i x k a)).card)
    (InnerFail : (E → Bool) → Prop)
    (hTerminal : ∀ a, InnerFail a →
      2 ≤ (orderedAnnulusActiveLabels s d
        (orderedAnnulusRegionMask s d (orderedAnnulusOuterStage Radius j₀ width N) a) Source (Front N)).card) :
    orderedFKEventMass s d J InnerFail ≤
      (∑ i ∈ Finset.range N, orderedFKEventMass s d J
        (fun a => ¬Good i (e i (orderedAnnulusRegionalProfile s d
          (orderedAnnulusOuterStage Radius j₀ width i) a)))) +
      (1-p)^N * (∑ a,fkFreeBondMarginal s d J a *
        (((orderedAnnulusActiveLabels s d
          (orderedAnnulusRegionMask s d (orderedAnnulusOuterStage Radius j₀ width 0) a) Source (Front 0)).card-1:ℕ):ℝ)) := by
  let R (i : ℕ) := orderedAnnulusOuterStage Radius j₀ width i
  let profile (i : ℕ) (a : E → Bool) := e i (orderedAnnulusRegionalProfile s d (R i) a)
  let old (i : ℕ) (x : X i) := orderedAnnulusStageCount s d (R i) Source (Front i) ((e i).symm x)
  let pre (i j : ℕ) (h : i<j) (x : X j) : X i := e i
    (orderedAnnulusProfileProject s d (orderedAnnulusOuterStage_mono Radius j₀ width i j h.le) ((e j).symm x))
  have hPre (i j : ℕ) (h : i<j) (a : E → Bool) : pre i j h (profile j a)=profile i a := by
    unfold pre profile
    rw [Equiv.symm_apply_apply,orderedAnnulusProfileProject_exposure]
  have hOld (i : ℕ) (a : E → Bool) : old i (profile i a) =
      (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d (R i) a) Source (Front i)).card := by
    unfold old profile orderedAnnulusStageCount
    rw [Equiv.symm_apply_apply,orderedAnnulusDecodeProfile_actual]
  have hUnread (i : ℕ) (x : X i) (hG : Good i x) (k : I) (hk : k ∈ Tests i x)
      (f : E) (hf : f ∈ S i x k) :
      orderedFKDoesNotRead (fun a => profile i a=x) f := by
    intro a c
    have hF := hFresh i x hG k hk f hf
    have hNe := orderedAnnulusRegionalProfile_unread s d (R i) f hF ((e i).symm x) a c
    change (e i (orderedAnnulusRegionalProfile s d (R i)
        (@Function.update _ _ (fun x y => Classical.propDecidable (x=y)) a f c))=x) ↔
      e i (orderedAnnulusRegionalProfile s d (R i) a)=x
    constructor
    · intro h'
      exact (congrArg (e i) (hNe.mp ((e i).injective (h'.trans ((e i).apply_symm_apply x).symm)))).trans ((e i).apply_symm_apply x)
    · intro h'
      exact (congrArg (e i) (hNe.mpr ((e i).injective (h'.trans ((e i).apply_symm_apply x).symm)))).trans ((e i).apply_symm_apply x)
  have h := orderedAnnulus_profile_iteration s d J hJ X profile pre hPre old Good Tests B S p hp
    hT hUnread hTrial (by intro i x hg a hx; rw [hOld]; exact hDrop i x hg a hx) N
  have hMono : orderedFKEventMass s d J InnerFail ≤
      orderedFKEventMass s d J (fun a => 2 ≤ old N (profile N a)) :=
    orderedFKEventMass_mono s d J hJ (fun a ha => (hOld N a).symm ▸ hTerminal a ha)
  apply hMono.trans
  unfold orderedFKEventMass
  -- Separate exact indicators from the elaborator's choice of decidable instances.
  have hLH : (∑ a, @ite ℝ (2 ≤ old N (profile N a)) (Classical.propDecidable _)
      (fkFreeBondMarginal s d J a) 0) =
      ∑ a, if 2 ≤ old N (profile N a) then fkFreeBondMarginal s d J a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 2 ≤ old N (profile N a) <;> simp [ha]
  rw [hLH]
  apply h.trans_eq
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    by_cases hG : Good i (profile i a)
    · have hG' : Good i (e i (orderedAnnulusRegionalProfile s d (orderedAnnulusOuterStage Radius j₀ width i) a)) := hG
      simp only [hG,hG',not_true_eq_false,if_false]
    · have hG' : ¬Good i (e i (orderedAnnulusRegionalProfile s d (orderedAnnulusOuterStage Radius j₀ width i) a)) := hG
      simp only [hG,hG',not_false_eq_true,if_true]
  · congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hOld]
 
end TFIMCKG
