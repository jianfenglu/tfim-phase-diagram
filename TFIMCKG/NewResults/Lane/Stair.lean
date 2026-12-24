module

public import TFIMCKG.NewResults.Lane.Scene

/-!
# A long crossing by two turns at a time

Appendix J.8.3–4, L5326–5347. Grow the bounding rectangle at its
upper right corner. A vertical bar first crosses the old horizontal
band. A rightward bar then crosses that extension above the old band.
After the two turns all paths may use the enlarged bounding rectangle.
-/

public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical

variable {L M a w n : ℕ} {K g ε c : ℝ} {x y : CylinderVertex L L → ℕ}
  {l r f t u : ℕ}

theorem Scene.step (h : Scene M a w n K g ε x y)
    (hl : l+w ≤ r) (hr : r ≤ u) (hu : u+w < r+a) (hf : f ≤ t) (ht : t+w < f+a)
    (h₁ : u+1 < L) (h₂ : t+w+1 < L)
    (hp : High (M := M) K g (Bar cylinderSrc cylinderDst x y l r f t) c) :
    High (M := M) K g (Bar cylinderSrc cylinderDst x y l u f (t+w))
      (c + fee K g ε n + fee K g ε n) := by
  have hw := h.hw
  have h₃ := h.bend (l := r-w) (r := r) (f := f) (t := t+w) (j := t+w)
    (by omega) h₂ (by omega) (by omega) ht (by
      rintro v ⟨_,h₀,_,h₃⟩
      exact ⟨by omega,by omega⟩) (by
      rintro v ⟨_,_,h₀,h₃⟩ _ _
      exact ⟨h₀,by omega⟩) (by
      rintro p ⟨hp,_⟩ q ⟨hq,_⟩
      exact Or.inl ⟨by omega,by omega⟩) (Or.inr rfl) hp
  have h₄ := h.swap.bend (l := t+1) (r := t+w) (f := r-w) (t := u) (j := u)
    h₂ h₁ (by omega) (by omega) (by omega) (by
      rintro v (⟨_,h₀,_,h₃⟩|⟨_,h₀,_,h₃⟩) <;> exact ⟨by omega,by omega⟩) (by
      rintro v (⟨_,_,_,h₀⟩ | ⟨h₀,h₃,_⟩) ha _
      · omega
      exact ⟨h₀,h₃.trans hr⟩) (by
      rintro p ⟨_,_,hp⟩ q ⟨hq,_⟩
      exact Or.inl ⟨by omega,by omega⟩) (Or.inr rfl) h₃
  apply h₄.mono (meshNonneg h.hK h.hg)
  intro U hU
  apply hU.mono
  · rintro v ((⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩)|⟨h₀,h₁,h₂,h₃⟩) <;>
      exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro p ⟨hp,h₀,h₁⟩
    exact ⟨hp,h₀,by omega⟩
  rintro p ⟨hp,h₀,h₁⟩
  exact ⟨hp,by omega,h₁⟩

theorem Scene.grow (h : Scene M a w n K g ε x y)
    {q : ℕ} (hq : q+w < a) (j : ℕ) (hl : l+w ≤ r) (hr : r ≤ l+w+j*q)
    (hu : r+1 < L) (hv : f+(j+1)*w+1 < L) (ht : (j+1)*w < a) :
    High (M := M) K g (Bar cylinderSrc cylinderDst x y l r f (f+(j+1)*w))
      (ε + 2*j*fee K g ε n) := by
  induction j generalizing r with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,Nat.cast_zero,mul_zero,
      zero_mul,add_zero] at hr ⊢
    have hb := h.along l r f (f+w) (by omega) (by omega) (by omega) hu (by simpa using hv)
    exact hb.mono (meshNonneg h.hK h.hg) fun _ h' => Many.pass h' h.hn
  | succ j ih =>
    let v := min r (l+w+j*q)
    rw [Nat.succ_mul] at hr
    rw [Nat.add_mul (j+1) 1,one_mul] at ht hv ⊢
    have hp := ih (r := v) (by unfold v; omega) (min_le_right ..)
      (by unfold v; omega) (by omega) (by omega)
    have hstep := h.step (u := r) (by omega) (min_le_left ..)
      (by omega) (by omega) (by omega) hu (by omega) hp
    rw [← Nat.add_assoc f]
    refine hstep.weaken (le_of_eq ?_)
    push_cast
    ring

/-- A height of 49 widths suffices for any length on the 12a torus. -/
theorem Scene.long (h : Scene M a w n K g ε x y)
    (hL : L = 12*a) (ha : 49*w < a) (hl : l+w ≤ r)
    (hu : r+1 < L) (hv : f+49*w+1 < L) :
    High (M := M) K g (Bar cylinderSrc cylinderDst x y l r f (f+49*w))
      (ε + 96 * fee K g ε n) := by
  have hw := h.hw
  have hh := h.grow (q := a/3) (by omega) 48 hl (by omega) hu hv ha
  norm_num at hh
  exact hh

end TFIMCKG.Lane
