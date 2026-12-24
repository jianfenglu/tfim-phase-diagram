module
public import TFIMCKG.OrderedAnnulusFourFaceEndpoint

/-! A forward route may cross the fourth-to-first-side seam.
Its unrolled endpoint still queries exactly the recorded clock. -/
@[expose] public noncomputable section
namespace TFIMCKG

private theorem orderedAnnulusTurn_four (L : ℕ) (x : OrderedRectSite L L) :
    orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding 4 x=x := by
  obtain ⟨x,y⟩ := x
  change (x.rev.rev,y.rev.rev)=(x,y)
  simp

theorem orderedAnnulusTurn_period (L q : ℕ) (x : OrderedRectSite L L) :
    orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding (q+4) x =
      orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding q x := by
  let e := (orderedSquareQuarterSites L).toEmbedding
  change e (e (e (e (orderedIterateEmbedding e q x)))) = _
  exact orderedAnnulusTurn_four L (orderedIterateEmbedding e q x)

theorem orderedAnnulusTurn_mod (L q : ℕ) (x : OrderedRectSite L L) :
    orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding (q%4) x =
      orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding q x := by
  have h (k : ℕ) :
      orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding (q%4+4*k) x =
        orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding (q%4) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show q%4+4*(k+1)=q%4+4*k+4 by omega,orderedAnnulusTurn_period]
      exact ih
  have hh := h (q/4)
  rw [Nat.mod_add_div] at hh
  exact hh.symm

theorem orderedAnnulusFaceSite_mod (j q x y : ℕ) :
    orderedAnnulusFaceSite j (q%4) x y=orderedAnnulusFaceSite j q x y := by
  unfold orderedAnnulusFaceSite
  rw [orderedAnnulusTurn_mod]

theorem orderedAnnulusClockVertex_mod {N H cx cy j : ℕ} (hj : 0<j)
    (M : ℕ) (F : OrderedAnnulusFit N H cx cy j) (p : ℕ) (t : Fin (M+1)) :
    orderedAnnulusAmbientClockVertex M F (p%(8*j)) t = orderedAnnulusAmbientClockVertex M F p t := by
  let L := 2*j
  have hL : 0<L := by unfold L; omega
  have hp : p=p%L+L*(p/L) := (Nat.mod_add_div p L).symm
  have hm : p%(8*j)=L*((p/L)%4)+p%L := by
    have hE := orderedAnnulusWindow_mod L (p/L) (p%L) (Nat.mod_lt _ hL)
    have hP : 4*L=8*j := by unfold L; ring
    rw [show L*(p/L)+p%L=p%L+L*(p/L) by omega,Nat.mod_add_div,hP] at hE
    exact hE
  have hIdx : orderedAnnulusFaceIndex j (p%(8*j)) = (p/L)%4 := by
    change (p%(8*j))/L=(p/L)%4
    rw [hm,Nat.add_comm,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt (Nat.mod_lt _ hL),zero_add]
  have hOff : orderedAnnulusFaceOffset j (p%(8*j)) = p%L := by
    change (p%(8*j))%L=p%L
    rw [hm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.mod_lt _ hL)]
  unfold orderedAnnulusAmbientClockVertex
  rw [hIdx,hOff,orderedAnnulusFaceSite_mod] <;> rfl

end TFIMCKG
