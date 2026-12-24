module

public import TFIMCKG.NewResults.Lane.Stair

/-!
# Connecting two transverse ends

Appendix J.8.3–4, L5322–5349. Only the ends need to be disjoint
across different trials. The long connecting band can be shared,
since the two-target argument charges distinct pairs of endpoints.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical

variable {L M a w n d : ℕ} {K g ε : ℝ} {x y : CylinderVertex L L → ℕ}

/-- A horizontal band above the targets, with two narrow extensions. -/
def arch (x y : CylinderVertex L L → ℕ) (d w l r : ℕ) :=
  box x y d (L-2*d) (24*d) (24*d+49*w) ∪
    box x y l (l+w-1) d (24*d+49*w) ∪ box x y r (r+w-1) d (24*d+49*w)

/-- Connection between the two lower ends in the extended region. -/
def Bridge (x y : CylinderVertex L L → ℕ) (d w l r : ℕ) (U : CylinderShape L L M) :=
  Pass cylinderSrc cylinderDst U (arch x y d w l r)
    (tip y x d l (l+w-1)) (tip y x d r (r+w-1))

theorem Scene.bridge (h : Scene M a w n K g ε x y)
    (hL : L = 12*a) (ha : 40*d ≤ a) (hd : 6*w ≤ d)
    {l r : ℕ} (hl : d ≤ l) (hl' : l+w ≤ 2*d) (hr : L-3*d ≤ r) (hr' : r+w ≤ L-2*d) :
    High (M := M) K g (Bridge x y d w l r) (ε + 98 * fee K g ε n) := by
  have hw := h.hw
  have hp := h.long (l := d) (r := L-2*d) (f := 24*d) hL
    (by omega) (by omega) (by omega) (by omega)
  have hj := meshNonneg (L := L) (M := M) h.hK h.hg
  have h₁ := h.bend (l := l) (r := l+w-1) (f := d) (t := 24*d+49*w) (j := d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      rintro v ⟨_,h₀,_,h₁⟩
      exact ⟨by omega,by omega⟩) (by
      rintro v ⟨_,_,h₀,h₁⟩ _ _
      exact ⟨by omega,h₁⟩) (by
      rintro p ⟨hp,_⟩ q ⟨hq,_⟩
      exact Or.inr ⟨by omega,by omega⟩) (Or.inl rfl) (hp.mono hj (fun _ h => Pass.flip h))
  have h₂ := h.bend (l := r) (r := r+w-1) (f := d) (t := 24*d+49*w) (j := d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      rintro v (⟨_,h₀,_,h₁⟩|⟨_,h₀,_,h₁⟩) <;> exact ⟨by omega,by omega⟩) (by
      rintro v (⟨_,_,h₀,h₁⟩|⟨_,_,h₀,h₁⟩) _ _ <;> exact ⟨by omega,h₁⟩) (by
      rintro p ⟨_,_,hp⟩ q ⟨hq,_⟩
      exact Or.inl ⟨by omega,by omega⟩) (Or.inl rfl) (h₁.mono hj (fun _ h => h.flip))
  exact h₂.weaken (le_of_eq (by ring))

end TFIMCKG.Lane
