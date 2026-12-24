module

public import TFIMCKG.NewResults.Lane.Template

/-!
# Simultaneous crossings for the entire list

Appendix J.8.4, L5337–5349. The list is fixed before the graph.
Each possible location pays for its own six-m trials. Neither the
location nor the direction is chosen by conditioning the FK law.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical

variable {L M N m n a b d w : ℕ} {K g ε : ℝ} {x y : CylinderVertex L L → ℕ}

theorem Scene.chains (h : Scene M a w n K g ε x y) (m : ℕ)
    (hL : L = 12*a) (ha : 40*d ≤ a) (hd : 6*w ≤ d) (hm : (6*m)*w ≤ d) :
    High (M := M) K g (chain x y d w (6*m)) (((6*m : ℕ) : ℝ) * (ε + 98 * fee K g ε n)) := by
  have ht (j : Fin (6*m)) : High (M := M) K g
      (Bridge x y d w (d+j.val*w) (L-3*d+j.val*w)) (ε + 98 * fee K g ε n) := by
    have hw := h.hw
    have hj := Nat.mul_le_mul_right w j.isLt
    rw [Nat.succ_mul] at hj
    exact h.bridge hL ha hd (by omega) (by omega) (by omega) (by omega)
  have hp := likely_all (meshNonneg h.hK h.hg) ht
  rw [Fintype.card_fin] at hp
  exact hp

variable [NeZero L]

/-- No dependence on the initial parity graph or its chosen targets. -/
def allChains (N m d w : ℕ) (U : CylinderShape L L M) :=
  ∀ j : Template N, chain (axis (origin L d j) j.2.1)
    (axis (origin L d j) (!j.2.1)) d w (6*m) U

def listCost (N m n : ℕ) (K g ε : ℝ) : ℝ :=
  Fintype.card (Template N) * (((6*m : ℕ) : ℝ) * ((n:ℝ)*ε + 98 * fee K g (n*ε) n))

theorem simultaneous [NeZero (a+b+a)] (N m : ℕ) (hK : 0 ≤ K) (hg : 0 < g)
    (hL : L = 12*a) (ha : 40*d ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hd : 6*(n*b) ≤ d) (hm : (6*m)*(n*b) ≤ d)
    (ht : ∀ z : CylinderVertex L L, ∀ j, armTestFailure a b M z j K g < ε) :
    High (L := L) (M := M) K g (allChains N m d (n*b)) (listCost N m n K g ε) := by
  have hw : 1 ≤ n*b := Nat.mul_pos hn hb
  have hs : b ≤ n*b := Nat.le_mul_of_pos_left _ hn
  have hu : 4*(a+b+a)+4 ≤ L := by omega
  have h (o : CylinderVertex L L) (i : Bool) :=
    bars o i hK hg (by omega : 1 ≤ a) hb hu ht n
  have hh (j : Template N) : Scene M a (n*b) n K g (n*ε)
      (axis (origin L d j) j.2.1) (axis (origin L d j) (!j.2.1)) := by
    refine ⟨hK,hg,hn,hw,axis_grid _ _,h _ _,?_⟩
    simpa only [Bool.not_not] using h (origin L d j) (!j.2.1)
  exact likely_all (meshNonneg hK hg) fun j => (hh j).chains m hL ha hd hm

theorem allChains.failure {U P : CylinderShape L L M} (h : allChains N m d w U)
    (hL : 50*d ≤ L) (hd : 6*w ≤ d) (hw : 1 ≤ w) (hm : (6*m)*w ≤ d)
    {j : Template N} {X Y : Set (GraphFKVertex (CylinderVertex L L) M)}
    (ht : Targets (origin L d j) j.2.1 d P X Y) (hle : P ≤ U)
    (hf : FlatBoth (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap L L M) (horizontalSwap L L M) U) :
    twoTargetFailure cylinderSrc cylinderDst X Y m
      (U ⊓ mask cylinderSrc cylinderDst (clear (origin L d j) j.2.1) M) :=
  ⟨(h j).pairs (axis_grid _ _) hL hd hw hm ht.left ht.right,ht.excludes U hle hf⟩

end TFIMCKG.Lane
