module

public import TFIMCKG.NewResults.Lane.Bars

/-!
# Adding one transverse rectangle to a crossing

Appendix J.8.4, p. 137, L5343. The new region is the union of
the previous region and a perpendicular bar. Only the section of
the region between the two sides of the bar needs to be checked.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical

variable {L M a w n : ℕ} {K g ε c : ℝ} {x y : CylinderVertex L L → ℕ}
  {H X Y : Set (CylinderVertex L L)} {l r f t j : ℕ}

def fee (K g ε : ℝ) (n : ℕ) := ε + 4 * Real.exp (8*K+2*g) / n

structure Scene (M a w n : ℕ) (K g ε : ℝ) (x y : CylinderVertex L L → ℕ) : Prop where
  hK : 0 ≤ K
  hg : 0 < g
  hn : 1 ≤ n
  hw : 1 ≤ w
  grid : Grid cylinderSrc cylinderDst {v | x v + 1 < L ∧ y v + 1 < L} x y
  along : Bars L M a w n K g ε x y
  across : Bars L M a w n K g ε y x

theorem Scene.swap (h : Scene M a w n K g ε x y) : Scene M a w n K g ε y x :=
  ⟨h.hK,h.hg,h.hn,h.hw,h.grid.swap.mono (fun _ h => ⟨h.2,h.1⟩),h.across,h.along⟩

theorem Scene.bend (h : Scene M a w n K g ε x y)
    (hu : r+1 < L) (hv : t+1 < L) (hl : l+w ≤ r+1) (hf : f ≤ t) (ht : t < f+a)
    (hH : ∀ v ∈ H, x v+1 < L ∧ y v+1 < L)
    (hs : ∀ v ∈ H, l ≤ x v → x v ≤ r → f ≤ y v ∧ y v ≤ t)
    (hXY : ∀ p ∈ X, ∀ q ∈ Y, (x p ≤ l ∧ r ≤ x q) ∨ (x q ≤ l ∧ r ≤ x p))
    (hj : j = f ∨ j = t)
    (hp : High (M := M) K g (fun U => Pass cylinderSrc cylinderDst U H X Y) c) :
    High (M := M) K g (fun U => Pass cylinderSrc cylinderDst U
      (H ∪ box x y l r f t) X (tip y x j l r)) (c + fee K g ε n) := by
  have hw := h.hw
  have h₀ : l ≤ r := by omega
  have hg : Grid cylinderSrc cylinderDst (H ∪ box x y l r f t) x y := by
    apply h.grid.mono
    rintro v (hv'|⟨_,h₁,_,h₂⟩)
    · exact hH v hv'
    exact ⟨by omega,by omega⟩
  have hs' : ∀ v ∈ H ∪ box x y l r f t, l ≤ x v → x v ≤ r → f ≤ y v ∧ y v ≤ t := by
    rintro v (hv'|hv')
    · exact hs v hv'
    exact fun _ _ => hv'.2.2
  have hj' := meshNonneg (L := L) (M := M) h.hK h.hg
  have hp' := hp.mono hj' (B := fun U => Pass cylinderSrc cylinderDst U
    (H ∪ box x y l r f t) X Y) fun _ hp => hp.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have hb := h.across f t l r hf ht hl hv hu
  unfold Batch at hb
  rw [box_swap y x] at hb
  unfold fee
  rw [← add_assoc]
  rcases hj with rfl|rfl
  · exact turn (cylinderCoupling_nonneg h.hK h.hK h.hK) h.hg (cylinderCoupling_incident_le h.hK)
      h.hn Set.subset_union_right (hg.cuts h₀ hs' Set.subset_union_right hXY
        (fun _ hp _ hq => Or.inl ⟨hp.1,hq.1⟩)) hp' hb
  exact turn (cylinderCoupling_nonneg h.hK h.hK h.hK) h.hg (cylinderCoupling_incident_le h.hK)
    h.hn Set.subset_union_right (hg.cuts h₀ hs' Set.subset_union_right hXY
      (fun _ hp _ hq => Or.inr ⟨hq.1,hp.1⟩)) hp' (hb.mono hj' (fun _ h => h.flip))

end TFIMCKG.Lane
