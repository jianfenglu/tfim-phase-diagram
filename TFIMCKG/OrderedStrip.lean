module

public import TFIMCKG.OrderedGraphTrotter

/-! An intrinsic path between outside rows must contain a crossing wholly
inside the intervening strip. This holds for multigraphs (including all
periodic imaginary-time links) and needs no planar drawing or FK wiring. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type*}

def fkRestrictToStrip (src dst : E → V) (height : V → ℕ) (a b : ℕ)
    (ω : E → Bool) (e : E) : Bool :=
  ω e && decide (a ≤ height (src e) ∧ height (src e) ≤ b ∧
    a ≤ height (dst e) ∧ height (dst e) ≤ b)

def fkIntrinsicStripCross (src dst : E → V) (height : V → ℕ) (a b : ℕ)
    (ω : E → Bool) : Prop :=
  ∃ x y, height x = a ∧ height y = b ∧
    fkIntrinsicConnected src dst (fkRestrictToStrip src dst height a b ω) x y

/-- If each active edge changes height by at most one, a connection from
below the strip to above it contains a genuine crossing of the strip.
The proof builds an explicit 2-color separator in the absence of a crossing. -/
theorem fkIntrinsicStripCross_of_connection (src dst : E → V) (height : V → ℕ) {a b : ℕ}
    (hab : a ≤ b) (ω : E → Bool) (hstep : ∀ e, ω e = true →
      height (src e) ≤ height (dst e)+1 ∧ height (dst e) ≤ height (src e)+1)
    {x y : V} (hx : height x ≤ a) (hy : b ≤ height y)
    (hxy : fkIntrinsicConnected src dst ω x y) :
    fkIntrinsicStripCross src dst height a b ω := by
  by_contra hn
  let R := fun z => ∃ w, height w = a ∧
    fkIntrinsicConnected src dst (fkRestrictToStrip src dst height a b ω) w z
  let p := fun z => height z < a ∨ (height z ≤ b ∧ R z)
  have bottom (z : V) (hz : height z ≤ a) : p z := by
    dsimp [p,R]
    by_cases h : height z < a
    · exact Or.inl h
    · exact Or.inr ⟨by omega, z, by omega, Relation.EqvGen.refl _⟩
  have top (z : V) (hz : b ≤ height z) : ¬p z := by
    intro h
    rcases h with h | ⟨h, w, hw, hz'⟩
    · omega
    · exact hn ⟨w,z,hw,by omega,hz'⟩
  have spread (z w : V) (hzw : height w ≤ height z+1)
      (hlink : a ≤ height z → height z ≤ b → a ≤ height w → height w ≤ b →
        fkIntrinsicConnected src dst (fkRestrictToStrip src dst height a b ω) z w)
      (hz : p z) : p w := by
    rcases hz with h₁ | ⟨h₂, u, hu, huz⟩
    · exact bottom w (by omega)
    · by_cases hw : height w ≤ a
      · exact bottom w hw
      · have hz' : a ≤ height z := by omega
        have hw' : height w ≤ b := by
          by_contra hn'
          have he : height z = b := by omega
          exact top z (by omega) (Or.inr ⟨h₂,u,hu,huz⟩)
        exact Or.inr ⟨hw',u,hu,Relation.EqvGen.trans _ _ _ huz (hlink hz' h₂ (by omega) hw')⟩
  have hcompat : fkColorCompatible src dst ω (fun z => decide (p z)) := by
    intro e he
    have hlink (hs₁ : a ≤ height (src e)) (hs₂ : height (src e) ≤ b)
        (ht₁ : a ≤ height (dst e)) (ht₂ : height (dst e) ≤ b) :
        fkIntrinsicConnected src dst (fkRestrictToStrip src dst height a b ω) (src e) (dst e) := by
      apply Relation.EqvGen.rel
      exact ⟨e, by simp [fkRestrictToStrip,he,hs₁,hs₂,ht₁,ht₂],rfl,rfl⟩
    have heq : p (src e) ↔ p (dst e) :=
      ⟨spread _ _ (hstep _ he).2 hlink,
      spread _ _ (hstep _ he).1 (fun h₁ h₂ h₃ h₄ =>
        Relation.EqvGen.symm _ _ (hlink h₃ h₄ h₁ h₂))⟩
    by_cases h : p (src e)
    · simp [h,heq.mp h]
    · simp [h, not_congr heq |>.mp h]
  have hc := fkIntrinsicConnected_color_eq hcompat hxy
  simp [bottom x hx, top y hy] at hc

variable [Fintype V] [Fintype E]

def fkPinnedEventProbability (src dst : E → V) (lo hi : Finset V) (J : E → ℝ)
    (D : (E → Bool) → Prop) : ℝ :=
  (∑ ω : E → Bool, if D ω then fkPinnedBondWeight src dst lo hi J true ω else 0) /
    (∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J true ω)

private theorem fkPinnedBondWeight_nonneg' (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (ω : E → Bool) :
    0 ≤ fkPinnedBondWeight src dst lo hi J true ω := by
  unfold fkPinnedBondWeight fkJointWeight
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> first | exact fkBondWeight_nonneg J hJ ω | rfl)

theorem fkPinnedEventProbability_mono (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) {D D' : (E → Bool) → Prop}
    (h : ∀ ω, D ω → D' ω) :
    fkPinnedEventProbability src dst lo hi J D ≤ fkPinnedEventProbability src dst lo hi J D' := by
  unfold fkPinnedEventProbability
  apply div_le_div_of_nonneg_right _
    (Finset.sum_nonneg fun ω _ => fkPinnedBondWeight_nonneg' src dst lo hi J hJ ω)
  apply Finset.sum_le_sum
  intro ω _
  by_cases h₁ : D ω
  · simp [h₁,h ω h₁]
  · by_cases h₂ : D' ω
    · simpa only [ite_eq_right h₁,ite_eq_left h₂] using fkPinnedBondWeight_nonneg' src dst lo hi J hJ ω
    · simp [h₁,h₂]

/-- Pin disconnection bounds the actual no-crossing event in the interior
strip. Neither the event nor its paths use boundary identifications. -/
theorem fkNoStripCrossProbability_le_pinDisconnection (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (height : V → ℕ) {a b : ℕ} (hab : a ≤ b)
    (hl : ∀ z ∈ lo, height z ≤ a) (hh : ∀ z ∈ hi, b ≤ height z)
    (hstep : ∀ e, height (src e) ≤ height (dst e)+1 ∧ height (dst e) ≤ height (src e)+1) :
    fkPinnedEventProbability src dst lo hi J (fun ω => ¬ fkIntrinsicStripCross src dst height a b ω)
      ≤ fkNoPinConnectionProbability src dst lo hi J := by
  change _ ≤ fkPinnedEventProbability src dst lo hi J (fkNoPinConnection src dst lo hi)
  apply fkPinnedEventProbability_mono src dst lo hi J hJ
  intro ω hω x hx y hy hxy
  exact hω (fkIntrinsicStripCross_of_connection src dst height hab ω (fun e _ => hstep e)
    (hl x hx) (hh y hy) hxy)

end TFIMCKG
