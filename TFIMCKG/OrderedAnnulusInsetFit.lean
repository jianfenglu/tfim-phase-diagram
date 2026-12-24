module
public import TFIMCKG.OrderedAnnulusStraightRect

/-! Literal spatial coordinate chart for the inset annulus in the
ordered joining lemma. The square is charted by [0,2j] × [0,2j];
the annulus is B_(j-1) minus B_(j-w), without either outer edge. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusInset (j w : ℕ) (u : ℕ × ℕ) : Prop :=
  0 < u.1 ∧ u.1 < 2*j ∧ 0 < u.2 ∧ u.2 < 2*j ∧
    (u.1 < w ∨ 2*j < u.1+w ∨ u.2 < w ∨ 2*j < u.2+w)

def orderedAnnulusTurn (j : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  (2*j-u.2,u.1)

theorem orderedAnnulusTurn_inset {j w : ℕ} {u : ℕ × ℕ}
    (h : orderedAnnulusInset j w u) :
    orderedAnnulusInset j w (orderedAnnulusTurn j u) := by
  rcases u with ⟨x,y⟩
  simp only [orderedAnnulusInset,orderedAnnulusTurn] at *
  omega

theorem orderedAnnulusTurn_iterate_inset {j w : ℕ} {u : ℕ × ℕ}
    (h : orderedAnnulusInset j w u) (i : ℕ) :
    orderedAnnulusInset j w ((orderedAnnulusTurn j)^[i] u) := by
  induction i with
  | zero => exact h
  | succ i hi =>
    rw [Function.iterate_succ_apply']
    exact orderedAnnulusTurn_inset hi

/-- All the actual row translates used by the straight chain lie in
the inset annulus, with the reflected three sides supplied by the
literal square rotation. No reference rectangle touches the
exposed outer frontier or the inner unrevealed square. -/
theorem orderedAnnulusBottomChain_fit {j w n h x₀ y₀ step blocks : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : x₀+blocks*step+n < 2*j)
    (hy : y₀+h < w) (hw : w ≤ j)
    (i : ℕ) (hi : i ≤ blocks) (u : OrderedRectSite n h) (q : ℕ) :
    orderedAnnulusInset j w ((orderedAnnulusTurn j)^[q]
      (x₀+i*step+u.1.val,y₀+u.2.val)) := by
  apply orderedAnnulusTurn_iterate_inset _ q
  unfold orderedAnnulusInset
  obtain ⟨u,v⟩ := u
  have hu := u.isLt
  have hv := v.isLt
  have hm := Nat.mul_le_mul_right step hi
  simp only
  omega

/-- The southwest connector can use the entire physical rectangle of
chosen depth, not merely its corner-to-corner witness. This protects
every intermediate graph edge during the corner join. -/
theorem orderedAnnulusCornerPatch_fit {j w n h : ℕ}
    (hn : 1+n < w) (hh : 1+h < w) (hw : w ≤ j)
    (u : OrderedRectSite n h) (q : ℕ) :
    orderedAnnulusInset j w ((orderedAnnulusTurn j)^[q] (1+u.1.val,1+u.2.val)) := by
  exact orderedAnnulusBottomChain_fit (x₀:=1) (y₀:=1) (step:=0) (blocks:=0)
    (by omega) (by omega) (by omega) hh hw 0 (by omega) u q

/-- The fresh inward endpoint of a noncorner contact on each face
really is in the first unexposed layer of the permitted annulus. -/
theorem orderedAnnulusInwardContact_fit {j w x : ℕ}
    (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw₀ : 1 < w) (hw₁ : w ≤ j) (q : ℕ) :
    orderedAnnulusInset j w ((orderedAnnulusTurn j)^[q] (x,1)) := by
  apply orderedAnnulusTurn_iterate_inset _ q
  unfold orderedAnnulusInset
  omega

end TFIMCKG
