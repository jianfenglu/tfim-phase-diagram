module

public import TFIMCKG.NewResults.Lane.Subbar

/-!
# A hitting budget for parallel subbars

Appendix J.8.4, p. 137, L5341. Each forbidden site can hit at
most one of the disjoint width-b intervals. Simultaneous tests
in the ordinary FK graph pay only their sum of errors.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Finset
open scoped Classical

variable {R E : Type} {M a b n l r f t : ℕ}

theorem gap (x : R → ℕ) (f : ℕ) (hb : 1 ≤ b) (F : Finset R) (hF : F.card < n) :
    ∃ i : Fin n, ∀ p, f+i.val*b ≤ x p → x p < f+i.val*b+b → p ∉ F := by
  have h : (F.image (fun p => (x p - f)/b)).card < (range n).card := by
    rw [card_range]
    exact card_image_le.trans_lt hF
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨⟨i,mem_range.mp hi⟩,?_⟩
  intro p hp ht hF'
  apply hi'
  refine mem_image.mpr ⟨p,hF',?_⟩
  change f+i*b ≤ x p at hp
  change x p < f+i*b+b at ht
  exact Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.add_mul,one_mul]; omega)

def Batch (s d : E → R) (x y : R → ℕ) (l r f t n : ℕ)
    (U : GraphFKEdge R E M → Bool) : Prop :=
  Many s d U (box x y l r f t) (tip x y l f t) (tip x y r f t) n

theorem batch {s d : E → R} {x y : R → ℕ} {U : GraphFKEdge R E M → Bool}
    (hb : 1 ≤ b) (hw : f+n*b ≤ t+1)
    (h : ∀ i : Fin n, Bar s d x y l r (f+i.val*b) (f+i.val*b+b-1) U) :
    Batch s d x y l r f t n U := by
  intro F hF
  obtain ⟨i,hi⟩ := gap y f hb F hF
  have ha := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at ha
  refine (h i).mono ?_ ?_ ?_
  · intro p hp
    have hd := hp.2.2
    exact ⟨⟨hp.1,hp.2.1,by omega,by omega⟩,hi p hp.2.2.1 (by omega)⟩
  · rintro p ⟨h₀,h₁,h₂⟩
    exact ⟨h₀,by omega,by omega⟩
  rintro p ⟨h₀,h₁,h₂⟩
  exact ⟨h₀,by omega,by omega⟩

variable {L : ℕ} [NeZero L] {K g ε : ℝ}

/-- Every bar of the prescribed dimensions admits the same error bound. -/
def Bars (L M a w n : ℕ) (K g ε : ℝ) (x y : CylinderVertex L L → ℕ) : Prop :=
  ∀ l r f t : ℕ, l ≤ r → r < l+a → f+w ≤ t+1 → r+1 < L → t+1 < L →
    High (M := M) K g (Batch cylinderSrc cylinderDst x y l r f t n) ε

theorem bars [NeZero (a+b+a)] (o : CylinderVertex L L) (i : Bool)
    (hK : 0 ≤ K) (hg : 0 < g) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hL : 4*(a+b+a)+4 ≤ L)
    (ht : ∀ z : CylinderVertex L L, ∀ j, armTestFailure a b M z j K g < ε) (n : ℕ) :
    Bars L M a (n*b) n K g (n*ε) (axis o i) (axis o (!i)) := by
  intro l r f t hl hr hw hu hv
  have hp (j : Fin n) := subbar o i hK hg ha hb hL ht hl hr hu
    (f := f+j.val*b) (by
      have h := Nat.mul_le_mul_right b j.isLt
      rw [Nat.succ_mul] at h
      omega)
  have hj := meshNonneg (L := L) (M := M) hK hg
  have hall := likely_all (I := Fin n) hj hp
  rw [Fintype.card_fin] at hall
  exact hall.mono hj fun _ h => batch hb hw h

end TFIMCKG.Lane
