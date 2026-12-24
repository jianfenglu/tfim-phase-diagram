module
public import TFIMCKG.OrderedAnnulusLocalRoute

/-! Actual tangential locality: all translated, rounded and turned
pieces are contained in one square patch about the old contact. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusSiteNear {L : ℕ} (r : ℕ) (u v : OrderedRectSite L L) : Prop :=
  u.1.val ≤ v.1.val+r ∧ v.1.val ≤ u.1.val+r ∧
  u.2.val ≤ v.2.val+r ∧ v.2.val ≤ u.2.val+r

theorem orderedAnnulusSiteNear_symm {L r : ℕ} {u v : OrderedRectSite L L}
    (h : orderedAnnulusSiteNear r u v) : orderedAnnulusSiteNear r v u := by
  unfold orderedAnnulusSiteNear at *
  omega

theorem orderedAnnulusSiteNear_triangle {L r r' : ℕ} {u v w : OrderedRectSite L L}
    (h : orderedAnnulusSiteNear r u v) (h' : orderedAnnulusSiteNear r' v w) :
    orderedAnnulusSiteNear (r+r') u w := by
  unfold orderedAnnulusSiteNear at *
  omega

theorem orderedAnnulusSiteNear_turn {L r : ℕ} {u v : OrderedRectSite L L}
    (h : orderedAnnulusSiteNear r u v) :
    orderedAnnulusSiteNear r (orderedSquareQuarterSites L u) (orderedSquareQuarterSites L v) := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨x',y'⟩
  change y.rev.val ≤ y'.rev.val+r ∧ y'.rev.val ≤ y.rev.val+r ∧
    x.val ≤ x'.val+r ∧ x'.val ≤ x.val+r
  simp only [Fin.val_rev]
  unfold orderedAnnulusSiteNear at h
  have hy := y.isLt
  have hy' := y'.isLt
  simp only at h
  omega

theorem orderedAnnulusSiteNear_iter {L r : ℕ} (q : ℕ) {u v : OrderedRectSite L L}
    (h : orderedAnnulusSiteNear r u v) :
    orderedAnnulusSiteNear r
      (orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding q u)
      (orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding q v) := by
  induction q with
  | zero => exact h
  | succ q ih => exact orderedAnnulusSiteNear_turn ih

def orderedAnnulusLocalCenter (j p : ℕ) : OrderedRectSite (2*j) (2*j) :=
  orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p) (orderedAnnulusFaceOffset j p) 0

def orderedAnnulusLocalFootprint (j w p l margin : ℕ) (u : OrderedRectSite (2*j) (2*j)) : Prop :=
  orderedAnnulusSiteNear (l+w+margin) (orderedAnnulusLocalCenter j p) u

private theorem orderedAnnulusSiteNear_base {L r a x y : ℕ}
    (ha : a ≤ L) (hx : x ≤ L) (hy : y ≤ L)
    (h₁ : a ≤ x+r) (h₂ : x ≤ a+r) (h₃ : y ≤ r) :
    orderedAnnulusSiteNear r ((Fin.ofNat (L+1) a,0):OrderedRectSite L L)
      (Fin.ofNat (L+1) x,Fin.ofNat (L+1) y) := by
  change a%(L+1) ≤ x%(L+1)+r ∧ x%(L+1) ≤ a%(L+1)+r ∧
    (0%(L+1)) ≤ y%(L+1)+r ∧ y%(L+1) ≤ (0%(L+1))+r
  simp only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy),Nat.zero_mod,zero_add]
  exact ⟨h₁,h₂,Nat.zero_le _,h₃⟩

private theorem orderedAnnulusSiteNear_turned_base {L r a x y : ℕ}
    (ha : a ≤ L) (hx : x ≤ L) (hy : y ≤ L)
    (h₁ : a ≤ (L-y)+r) (h₂ : L-y ≤ a+r) (h₃ : x ≤ r) :
    orderedAnnulusSiteNear r ((Fin.ofNat (L+1) a,0):OrderedRectSite L L)
      (orderedSquareQuarterSites L (Fin.ofNat (L+1) x,Fin.ofNat (L+1) y)) := by
  change a%(L+1) ≤ (Fin.ofNat (L+1) y).rev.val+r ∧ (Fin.ofNat (L+1) y).rev.val ≤ a%(L+1)+r ∧
    (0%(L+1)) ≤ x%(L+1)+r ∧ x%(L+1) ≤ (0%(L+1))+r
  simp only [Fin.val_rev,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy),Nat.zero_mod,zero_add]
  exact ⟨by omega,by omega,Nat.zero_le _,h₃⟩

theorem orderedAnnulusLocalFootprint_route {j w p l d z : ℕ} (hj : 0 < j)
    (hl : l < 2*j) (hw : w ≤ j) (hz : z < w) :
    orderedAnnulusLocalRouteSupport j w (orderedAnnulusLocalFootprint j w p l d) p l d z := by
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j (p+l)
  let q := orderedAnnulusFaceIndex j p
  let q' := orderedAnnulusFaceIndex j (p+l)
  have ha : a < 2*j := Nat.mod_lt _ (by omega)
  have hb : b < 2*j := Nat.mod_lt _ (by omega)
  rcases orderedAnnulus_shortPerimeter_segments hj hl with ⟨hs,hd⟩|⟨hs,hd⟩
  · change b = a+l at hd
    change (q'=q → orderedAnnulusLocalStrip j w _ q a b d) ∧
      (q'=q+1 → orderedAnnulusLocalStrip j w _ q a (2*j-z) d ∧
        orderedAnnulusLocalStrip j w _ q' z b d)
    constructor
    · intro _ X Y hLo hHi hX hY
      unfold orderedAnnulusLocalFootprint orderedAnnulusLocalCenter orderedAnnulusFaceSite
      apply orderedAnnulusSiteNear_iter q
      exact orderedAnnulusSiteNear_base ha.le hX (by omega) (by omega) (by omega) (by omega)
    · intro ht
      have hs' : q'=q := hs
      omega
  · change 2*j-a+b = l at hd
    change (q'=q → orderedAnnulusLocalStrip j w _ q a b d) ∧
      (q'=q+1 → orderedAnnulusLocalStrip j w _ q a (2*j-z) d ∧
        orderedAnnulusLocalStrip j w _ q' z b d)
    constructor
    · intro ht
      have hs' : q'=q+1 := hs
      omega
    · intro ht
      constructor
      · intro X Y hLo hHi hX hY
        unfold orderedAnnulusLocalFootprint orderedAnnulusLocalCenter orderedAnnulusFaceSite
        apply orderedAnnulusSiteNear_iter q
        exact orderedAnnulusSiteNear_base ha.le hX (by omega) (by omega) (by omega) (by omega)
      · intro X Y hLo hHi hX hY
        unfold orderedAnnulusLocalFootprint orderedAnnulusLocalCenter orderedAnnulusFaceSite
        change orderedAnnulusSiteNear _ ((orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q)
          (Fin.ofNat (2*j+1) a,Fin.ofNat (2*j+1) 0))
          ((orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q')
          (Fin.ofNat (2*j+1) X,Fin.ofNat (2*j+1) Y))
        rw [ht,orderedIterateEmbedding_succ_right]
        apply orderedAnnulusSiteNear_iter q
        exact orderedAnnulusSiteNear_turned_base ha.le hX (by omega) (by omega) (by omega) (by omega)

end TFIMCKG
