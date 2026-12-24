module
public import TFIMCKG.OrderedHardPinCollapse

/-! Simultaneous reindexing of vertices, physical bonds and prescribed
plus spins in an exact finite FK event, including reversed edge labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype W] in
theorem orderedJointWeight_iso (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (J : E → ℝ) (K : F → ℝ)
    (hE : orderedIncidenceIso ev ee s d s' d') (hJ : ∀ e, J e = K (ee e))
    (ω : E → Bool) (η : F → Bool) (hω : ∀ e, ω e = η (ee e))
    (z : V → Bool) (z' : W → Bool) (hz : ∀ v, z v = z' (ev v)) :
    fkJointWeight s d J ω z = fkJointWeight s' d' K η z' := by
  have hW : fkBondWeight J ω = fkBondWeight K η := by
    apply Fintype.prod_equiv ee
    intro e
    rw [hJ e,hω e]
  have hC : fkColorCompatible s d ω z ↔ fkColorCompatible s' d' η z' := by
    constructor
    · intro h e ho
      obtain ⟨b,rfl⟩ := ee.surjective e
      have hb := h b ((hω b).trans ho)
      rcases hE b with ⟨hs,hd⟩|⟨hs,hd⟩
      · rwa [←hs,←hd,←hz,←hz]
      · rwa [←hd,←hs,←hz,←hz,eq_comm]
    · intro h e ho
      have hb := h (ee e) ((hω e).symm.trans ho)
      rcases hE e with ⟨hs,hd⟩|⟨hs,hd⟩
      · rwa [hz,hz,hs,hd]
      · rwa [hz,hz,hs,hd,eq_comm]
  simp only [fkJointWeight,hC,hW]

theorem orderedPinnedBondWeight_iso (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (J : E → ℝ) (K : F → ℝ)
    (lo hi : Finset V) (lo' hi' : Finset W)
    (hE : orderedIncidenceIso ev ee s d s' d') (hJ : ∀ e, J e = K (ee e))
    (hP : ∀ v, (v ∈ lo ∨ v ∈ hi) ↔ (ev v ∈ lo' ∨ ev v ∈ hi'))
    (ω : E → Bool) (η : F → Bool) (hω : ∀ e, ω e = η (ee e)) :
    fkPinnedBondWeight s d lo hi J true ω = fkPinnedBondWeight s' d' lo' hi' K true η := by
  classical
  let p := Equiv.arrowCongr ev (Equiv.refl Bool)
  have hp (z : V → Bool) (x : V) : z x = p z (ev x) := by simp [p]
  unfold fkPinnedBondWeight
  apply Fintype.sum_equiv p
  intro z
  have htrue (z : V → Bool) : fkPins lo hi true z ↔ ∀ v, v ∈ lo ∨ v ∈ hi → z v = true := by
    constructor
    · rintro ⟨h1,h2⟩ v (h|h)
      · exact h1 v h
      · exact h2 v h
    · intro z
      exact ⟨fun v h => z v (.inl h),fun v h => z v (.inr h)⟩
  have htrue' (z : W → Bool) : fkPins lo' hi' true z ↔ ∀ v, v ∈ lo' ∨ v ∈ hi' → z v = true := by
    constructor
    · rintro ⟨h1,h2⟩ v (h|h)
      · exact h1 v h
      · exact h2 v h
    · intro z
      exact ⟨fun v h => z v (.inl h),fun v h => z v (.inr h)⟩
  have hh : fkPins lo hi true z ↔ fkPins lo' hi' true (p z) := by
    rw [htrue,htrue']
    constructor
    · intro h w hw
      obtain ⟨v,rfl⟩ := ev.surjective w
      exact (hp z v).symm.trans (h v ((hP v).mpr hw))
    · intro h v hv
      exact (hp z v).trans (h (ev v) ((hP v).mp hv))
  rw [hh,orderedJointWeight_iso ev ee s d s' d' J K hE hJ ω η hω z (p z) (hp z)]

theorem orderedPinnedEventProbability_iso (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (J : E → ℝ) (K : F → ℝ)
    (lo hi : Finset V) (lo' hi' : Finset W)
    (hE : orderedIncidenceIso ev ee s d s' d') (hJ : ∀ e, J e = K (ee e))
    (hP : ∀ v, (v ∈ lo ∨ v ∈ hi) ↔ (ev v ∈ lo' ∨ ev v ∈ hi'))
    (D : (E → Bool) → Prop) (D' : (F → Bool) → Prop)
    (hD : ∀ y, D (y ∘ ee) ↔ D' y) :
    fkPinnedEventProbability s d lo hi J D = fkPinnedEventProbability s' d' lo' hi' K D' := by
  classical
  let p := Equiv.arrowCongr ee (Equiv.refl Bool)
  have hp (ω : E → Bool) (e : E) : ω e = p ω (ee e) := by simp [p]
  have he (ω : E → Bool) : D ω ↔ D' (p ω) := by
    have hw : ω = p ω ∘ ee := funext (hp ω)
    exact (congrArg D hw).to_iff.trans (hD (p ω))
  unfold fkPinnedEventProbability
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv p
    intro ω
    rw [he,orderedPinnedBondWeight_iso ev ee s d s' d' J K lo hi lo' hi' hE hJ hP ω (p ω) (hp ω)]
  · apply Fintype.sum_equiv p
    intro ω
    exact orderedPinnedBondWeight_iso ev ee s d s' d' J K lo hi lo' hi' hE hJ hP ω (p ω) (hp ω)

end TFIMCKG
