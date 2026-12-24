module

public import TFIMCKG.NewResults.Lane.Tab

/-!
# A family of distinct projected endpoint pairs

Appendix J.8.4, p. 138, L5347–5349. Group the two ends of each
passage by the same index. A forbidden site rules out at most one
index. The connecting portions above the targets can overlap.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {L M d w n l r : ℕ} {x y : CylinderVertex L L → ℕ}
  {U P : CylinderShape L L M}
  {X Y : Set (GraphFKVertex (CylinderVertex L L) M)}

def frame (x y : CylinderVertex L L → ℕ) : Set (CylinderVertex L L) :=
  {v | x v+1 < L ∧ y v+1 < L}

def chain (x y : CylinderVertex L L → ℕ) (d w n : ℕ) (U : CylinderShape L L M) :=
  ∀ i : Fin n, Bridge x y d w (d+i.val*w) (L-3*d+i.val*w) U

theorem Bridge.pair (h : Bridge x y d w l r U)
    (hg : Grid cylinderSrc cylinderDst (frame x y) x y)
    (hL : 50*d ≤ L) (hd : 6*w ≤ d) (hw : 1 ≤ w)
    (hl : d ≤ l) (hl' : l+w ≤ 2*d) (hr : L-3*d ≤ r) (hr' : r+w ≤ L-2*d)
    (hx : Across x y d d (2*d) P X) (hy : Across x y d (L-3*d) (L-2*d) P Y) :
    ∃ p q, projectedPair cylinderSrc cylinderDst X Y
      (U ⊓ mask cylinderSrc cylinderDst (frame x y) M) p q ∧
      l ≤ x p ∧ x p < l+w ∧ r ≤ x q ∧ x q < r+w := by
  have hi : arch x y d w l r ⊆ frame x y := by
    rintro v ((⟨_,h₁,_,h₂⟩|⟨_,h₁,_,h₂⟩)|⟨_,h₁,_,h₂⟩) <;> exact ⟨by omega,by omega⟩
  have h₁ := hg.mono hi
  obtain ⟨a,b,ha,hb,hp⟩ := h
  have ha' := ha.2
  have hb' := hb.2
  obtain ⟨p,hpx,hl₁,hl₂,hp'⟩ := hx.hit (hg.mono (by
    rintro v ⟨_,h₁,_,h₂⟩
    exact ⟨by omega,by omega⟩)) hl (by omega) (by omega) (by omega) h₁ ha (by omega) (by
      rintro z ((⟨_,_,hz,_⟩|⟨ht,ht',hz,_⟩)|⟨ht,_⟩) h h' h''
      · omega
      · exact ⟨ht,ht',hz⟩
      omega) hp
  obtain ⟨q,hqy,hr₁,hr₂,hq'⟩ := hy.hit (hg.mono (by
    rintro v ⟨_,h₁,_,h₂⟩
    exact ⟨by omega,by omega⟩)) hr (by omega) (by omega) (by omega) h₁ hb (by omega) (by
      rintro z ((⟨_,_,hz,_⟩|⟨_,ht,_⟩)|⟨ht,ht',hz,_⟩) h h' h''
      · omega
      · omega
      exact ⟨ht,ht',hz⟩) hp.symm
  have hc := ((hp'.symm.trans hp).trans hq').mono (Set.preimage_mono hi)
  exact ⟨p.1,q.1,⟨hpx,hqy,p.2,q.2,hc.path⟩,hl₁,by omega,hr₁,by omega⟩

theorem chain.pairs (h : chain x y d w n U)
    (hg : Grid cylinderSrc cylinderDst (frame x y) x y)
    (hL : 50*d ≤ L) (hd : 6*w ≤ d) (hw : 1 ≤ w) (hn : n*w ≤ d)
    (hx : Across x y d d (2*d) P X) (hy : Across x y d (L-3*d) (L-2*d) P Y) :
    pairBudget cylinderSrc cylinderDst X Y (U ⊓ mask cylinderSrc cylinderDst (frame x y) M) n := by
  intro F hF
  let fold (p : CylinderVertex L L) := if x p < 2*d then x p-d else x p-(L-3*d)
  obtain ⟨i,hi⟩ := gap fold 0 hw F hF
  have hiz := Nat.mul_le_mul_right w i.isLt
  rw [Nat.succ_mul] at hiz
  obtain ⟨p,q,hp,h₁,h₂,h₃,h₄⟩ := (h i).pair hg hL hd hw
    (by omega) (by omega) (by omega) (by omega) hx hy
  refine ⟨p,q,hp,hi p ?_ ?_,hi q ?_ ?_⟩ <;> unfold fold <;> split <;> omega

end TFIMCKG.Lane
