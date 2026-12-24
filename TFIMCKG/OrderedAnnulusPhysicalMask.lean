module
public import TFIMCKG.OrderedAnnulusInwardBond
public import TFIMCKG.OrderedFKMeshCorridorRates

/-! Observable mask for a physical annular contact join: interior
inset edges together with precisely the two selected incoming
bridge windows, without opening any other frontier bond. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusContactMask {j M : ℕ} (w : ℕ) (add : Finset (OrderedSquareMeshEdge j M))
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M) : Bool :=
  orderedAnnulusMeshMask w a e || (a e && decide (e ∈ add))

theorem orderedAnnulusContactMask_monotone {j M : ℕ} (w : ℕ)
    (add : Finset (OrderedSquareMeshEdge j M)) :
    Monotone (orderedAnnulusContactMask w add) := by
  intro a a' ha e
  have h := orderedAnnulusMeshMask_mono w ha e
  have he := ha e
  unfold orderedAnnulusContactMask
  cases h₁ : orderedAnnulusMeshMask w a e <;> cases h₂ : orderedAnnulusMeshMask w a' e <;>
    cases h₃ : a e <;> cases h₄ : a' e <;> cases hd : decide (e ∈ add) <;> simp_all

theorem orderedAnnulusContactMask_ge {j M : ℕ} (w : ℕ)
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool) :
    orderedAnnulusMeshMask w a ≤ orderedAnnulusContactMask w add a := by
  intro e
  unfold orderedAnnulusContactMask
  cases orderedAnnulusMeshMask w a e <;> simp

theorem orderedAnnulusContactMask_preserves {j M : ℕ} (w : ℕ)
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool)
    (e : OrderedSquareMeshEdge j M) (h : e ∈ add) (ha : a e = true) :
    orderedAnnulusContactMask w add a e = true := by
  simp [orderedAnnulusContactMask, h,ha]

theorem orderedAnnulusFreshColumn_fit {j M w q x : ℕ}
    (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw₀ : 1 < w) (hw : w ≤ j) :
    let u := (orderedAnnulusFaceSite j q x 1, (0 : Fin (M+1)))
    orderedAnnulusInset j w (u.1.1.val,u.1.2.val) := by
  let u : OrderedSquareMeshVertex j M := ((Fin.ofNat (2*j+1) x,Fin.ofNat (2*j+1) 1),0)
  have hu : orderedAnnulusInset j w (u.1.1.val,u.1.2.val) := by
    change orderedAnnulusInset j w (x%(2*j+1),1%(2*j+1))
    rw [Nat.mod_eq_of_lt (by omega : x < 2*j+1),Nat.mod_eq_of_lt (by omega : 1 < 2*j+1)]
    exact orderedAnnulusInwardContact_fit hx₀ hx₁ hw₀ hw 0
  have h := orderedSquareQuarterIter_inset (w:=w) q u hu
  dsimp only at h ⊢
  unfold u at h
  rw [orderedSquareQuarterIter_meshSites_time] at h
  exact h

theorem orderedAnnulusContactMask_preserves_rod {j M w q x : ℕ}
    (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw₀ : 1 < w) (hw : w ≤ j)
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool)
    (t : Fin (M+1)) (ha : a (.inr (orderedAnnulusFaceSite j q x 1,t)) = true) :
    orderedAnnulusContactMask w add a (.inr (orderedAnnulusFaceSite j q x 1,t)) = true := by
  let u := orderedAnnulusFaceSite j q x 1
  have h := orderedAnnulusFreshColumn_fit (j:=j) (M:=M) (w:=w) (q:=q) hx₀ hx₁ hw₀ hw
  have hF := orderedAnnulusMeshMask_of_fit (j:=j) (M:=M) (w:=w) a
    (.inr (u,t)) (by exact h) (by exact h)
  unfold orderedAnnulusContactMask
  rw [hF]
  simp [u,ha]

end TFIMCKG
