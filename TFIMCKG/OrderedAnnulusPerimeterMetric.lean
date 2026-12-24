module
public import TFIMCKG.OrderedAnnulusLocalFootprint
public import TFIMCKG.OrderedAnnulusPatchColor

/-! Conversion from a common physical patch footprint to cyclic
perimeter separation. Includes the fourth-to-first-side wrap. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem orderedAnnulusFaceSite_boundaryCoords {j a : ℕ} (q : Fin 4) (ha : a ≤ 2*j) :
    let s := orderedAnnulusFaceSite j q.val a 0
    (s.1.val,s.2.val) = ![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q := by
  have hM : a%(2*j+1)=a := Nat.mod_eq_of_lt (by omega)
  have hz : (0:ℕ)%(2*j+1)=0 := Nat.zero_mod _
  have hRev : (Fin.ofNat (2*j+1) a).rev.val = 2*j-a := by
    simp [Fin.val_rev,Fin.val_ofNat,hM]
  have hZeroRev : (0:Fin (2*j+1)).rev.val = 2*j := by simp [Fin.val_rev]
  fin_cases q
  · change (a%(2*j+1),0) = (a,0)
    rw [hM]
  · change ((0:Fin (2*j+1)).rev.val,a%(2*j+1)) = (2*j,a)
    rw [hZeroRev,hM]
  · change ((Fin.ofNat (2*j+1) a).rev.val,(0:Fin (2*j+1)).rev.val) = (2*j-a,2*j)
    rw [hRev,hZeroRev]
  · change (((0:Fin (2*j+1)).rev.rev).val,(Fin.ofNat (2*j+1) a).rev.val) = (0,2*j-a)
    simp [hM]

theorem orderedAnnulusCenters_cyclic_le {j p q r : ℕ}
    (hpq : p < q) (hq : q < 8*j) (hr : r < 2*j)
    (h : orderedAnnulusSiteNear r (orderedAnnulusLocalCenter j p) (orderedAnnulusLocalCenter j q)) :
    q-p ≤ 2*r ∨ 8*j-(q-p) ≤ 2*r := by
  have hj : 0 < 2*j := by omega
  let i := orderedAnnulusFaceIndex j p
  let k := orderedAnnulusFaceIndex j q
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j q
  have hi : i < 4 := (Nat.div_lt_iff_lt_mul hj).mpr (by omega)
  have hk : k < 4 := (Nat.div_lt_iff_lt_mul hj).mpr (by omega)
  have ha : a < 2*j := Nat.mod_lt _ hj
  have hb : b < 2*j := Nat.mod_lt _ hj
  have hp' : a+2*j*i=p := Nat.mod_add_div p (2*j)
  have hq' : b+2*j*k=q := Nat.mod_add_div q (2*j)
  have hCi := orderedAnnulusFaceSite_boundaryCoords (j:=j) (a:=a) ⟨i,hi⟩ ha.le
  have hCk := orderedAnnulusFaceSite_boundaryCoords (j:=j) (a:=b) ⟨k,hk⟩ hb.le
  unfold orderedAnnulusSiteNear at h
  have hCix : (orderedAnnulusFaceSite j i a 0).1.val =
    (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] (⟨i,hi⟩ : Fin 4)).1 := congrArg Prod.fst hCi
  have hCiy : (orderedAnnulusFaceSite j i a 0).2.val =
    (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] (⟨i,hi⟩ : Fin 4)).2 := congrArg Prod.snd hCi
  have hCkx : (orderedAnnulusFaceSite j k b 0).1.val =
    (![(b,0),(2*j,b),(2*j-b,2*j),(0,2*j-b)] (⟨k,hk⟩ : Fin 4)).1 := congrArg Prod.fst hCk
  have hCky : (orderedAnnulusFaceSite j k b 0).2.val =
    (![(b,0),(2*j,b),(2*j-b,2*j),(0,2*j-b)] (⟨k,hk⟩ : Fin 4)).2 := congrArg Prod.snd hCk
  change (orderedAnnulusFaceSite j i a 0).1.val ≤ (orderedAnnulusFaceSite j k b 0).1.val+r ∧
    (orderedAnnulusFaceSite j k b 0).1.val ≤ (orderedAnnulusFaceSite j i a 0).1.val+r ∧
    (orderedAnnulusFaceSite j i a 0).2.val ≤ (orderedAnnulusFaceSite j k b 0).2.val+r ∧
    (orderedAnnulusFaceSite j k b 0).2.val ≤ (orderedAnnulusFaceSite j i a 0).2.val+r at h
  rw [hCix,hCiy,hCkx,hCky] at h
  interval_cases i <;> interval_cases k <;> simp at h <;> omega

end TFIMCKG
