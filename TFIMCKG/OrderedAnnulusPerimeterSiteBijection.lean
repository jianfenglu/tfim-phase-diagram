module
public import TFIMCKG.OrderedAnnulusFourFaceEndpoint
public import TFIMCKG.OrderedAnnulusFrontierCard

/-! Noncorner perimeter offsets label each genuine frontier site
once, including in a larger common ambient square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedAnnulusClockSite (B j : ℕ) (hB : j≤B) (p : ℕ) : OrderedRectSite (2*B) (2*B) :=
  (orderedAnnulusAmbientClockVertex 0 (orderedAnnulusCenteredFit B j hB) p 0).1

def orderedAnnulusNoncornerOffsets (j : ℕ) : Finset ℕ :=
  (Finset.range (8*j)).filter fun p => 0<orderedAnnulusFaceOffset j p

theorem orderedAnnulusClockSite_coord (B j : ℕ) (hB : j≤B) (q : Fin 4) (a : ℕ) (ha : a<2*j) :
    let z := orderedAnnulusClockSite B j hB (2*j*q.val+a)
    (z.1.val,z.2.val) = ![(B-j+a,B-j),(B+j,B-j+a),(B+j-a,B+j),(B-j,B+j-a)] q := by
  dsimp only
  have hj : 0<2*j := by omega
  have hIdx : orderedAnnulusFaceIndex j (2*j*q.val+a)=q.val := by
    unfold orderedAnnulusFaceIndex
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hj,Nat.div_eq_of_lt ha,zero_add]
  have hOff : orderedAnnulusFaceOffset j (2*j*q.val+a)=a := by
    unfold orderedAnnulusFaceOffset
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  unfold orderedAnnulusClockSite orderedAnnulusAmbientClockVertex
  rw [hIdx,hOff]
  have h := orderedAnnulusFaceSite_boundaryCoords q ha.le
  have hx : (orderedAnnulusFaceSite j q.val a 0).1.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).1 := congrArg Prod.fst h
  have hy : (orderedAnnulusFaceSite j q.val a 0).2.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).2 := congrArg Prod.snd h
  change (B-j+(orderedAnnulusFaceSite j q.val a 0).1.val,B-j+(orderedAnnulusFaceSite j q.val a 0).2.val)=_
  rw [hx,hy]
  fin_cases q <;> simp <;> omega

theorem orderedAnnulusNoncornerOffset_coords (j p : ℕ) (hp : p∈orderedAnnulusNoncornerOffsets j) :
    ∃ q : Fin 4, ∃ a, 0<a ∧ a<2*j ∧ p=2*j*q.val+a := by
  obtain ⟨hp',hPos⟩ := Finset.mem_filter.mp hp
  have hP := Finset.mem_range.mp hp'
  have hj : 0<2*j := by omega
  refine ⟨⟨p/(2*j),(Nat.div_lt_iff_lt_mul hj).mpr (by omega)⟩,p%(2*j),hPos,Nat.mod_lt _ hj,?_⟩
  exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _) |>.symm

theorem orderedAnnulusNoncornerOffset_mem (j : ℕ) (q : Fin 4) (a : ℕ) (ha : 0<a) (hj : a<2*j) :
    2*j*q.val+a∈orderedAnnulusNoncornerOffsets j := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_,?_⟩
  · have h := q.isLt
    have hh : 2*j*q.val≤2*j*3 := Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold orderedAnnulusFaceOffset
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    exact ha

theorem orderedAnnulusClockSite_image (B j : ℕ) (hB : j≤B) (p : ℕ)
    (hp : p∈orderedAnnulusNoncornerOffsets j) :
    orderedAnnulusClockSite B j hB p∈orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j := by
  obtain ⟨q,a,ha,hi,rfl⟩ := orderedAnnulusNoncornerOffset_coords j p hp
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,orderedAnnulusFourFace_noncorner B j 0 hB q a ha hi 0⟩

private theorem orderedAnnulusPerimeter_coord_inj (B j : ℕ) (hB : j≤B) (q q' : Fin 4)
    (a b : ℕ) (ha : 0<a) (ha' : a<2*j) (hb : 0<b) (hb' : b<2*j)
    (h : ![(B-j+a,B-j),(B+j,B-j+a),(B+j-a,B+j),(B-j,B+j-a)] q =
      ![(B-j+b,B-j),(B+j,B-j+b),(B+j-b,B+j),(B-j,B+j-b)] q') :
    q=q' ∧ a=b := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  clear h
  fin_cases q <;> fin_cases q' <;> simp at hx hy ⊢ <;> omega

theorem orderedAnnulusClockSite_inj (B j : ℕ) (hB : j≤B) (p p' : ℕ)
    (hp : p∈orderedAnnulusNoncornerOffsets j) (hp' : p'∈orderedAnnulusNoncornerOffsets j)
    (he : orderedAnnulusClockSite B j hB p=orderedAnnulusClockSite B j hB p') : p=p' := by
  obtain ⟨q,a,ha,ha',rfl⟩ := orderedAnnulusNoncornerOffset_coords j p hp
  obtain ⟨q',b,hb,hb',rfl⟩ := orderedAnnulusNoncornerOffset_coords j p' hp'
  have h1 := orderedAnnulusClockSite_coord B j hB q a ha'
  have h2 := orderedAnnulusClockSite_coord B j hB q' b hb'
  have h := orderedAnnulusPerimeter_coord_inj B j hB q q' a b ha ha' hb hb'
    (h1.symm.trans ((congrArg (fun z : OrderedRectSite (2*B) (2*B) => (z.1.val,z.2.val)) he).trans h2))
  rw [h.1,h.2]

theorem orderedAnnulusClockSite_surj (B j : ℕ) (hB : j≤B)
    (z : OrderedRectSite (2*B) (2*B)) (hz : z∈orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j) :
    ∃ p∈orderedAnnulusNoncornerOffsets j, orderedAnnulusClockSite B j hB p=z := by
  have hn := (Finset.mem_filter.mp hz).2
  unfold orderedAnnulusNoncorner at hn
  dsimp only [Prod.fst,Prod.snd] at hn
  have hBuild (q : Fin 4) (a : ℕ) (ha : 0<a) (ha' : a<2*j)
      (h : ![(B-j+a,B-j),(B+j,B-j+a),(B+j-a,B+j),(B-j,B+j-a)] q =
        (z.1.val,z.2.val)) :
      ∃ p∈orderedAnnulusNoncornerOffsets j, orderedAnnulusClockSite B j hB p=z := by
    refine ⟨2*j*q.val+a,orderedAnnulusNoncornerOffset_mem j q a ha ha',?_⟩
    have hh := (orderedAnnulusClockSite_coord B j hB q a ha').trans h
    exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh))
  rcases hn with ⟨hx,hy⟩|⟨hy,hx⟩
  · by_cases hz' : z.1.val≤B
    · apply hBuild 3 (B+j-z.2.val) (by omega) (by omega)
      simp; omega
    · apply hBuild 1 (z.2.val-(B-j)) (by omega) (by omega)
      simp; omega
  · by_cases hz' : z.2.val≤B
    · apply hBuild 0 (z.1.val-(B-j)) (by omega) (by omega)
      simp; omega
    · apply hBuild 2 (B+j-z.1.val) (by omega) (by omega)
      simp; omega

theorem orderedAnnulusClockSite_mass (B j : ℕ) (hB : j≤B)
    (v : OrderedRectSite (2*B) (2*B) → ℝ) :
    (∑ p∈orderedAnnulusNoncornerOffsets j,v (orderedAnnulusClockSite B j hB p)) =
      ∑ z∈orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j,v z := by
  apply Finset.sum_bij (fun p _ => orderedAnnulusClockSite B j hB p)
    (orderedAnnulusClockSite_image B j hB)
  · intro p hp q hq he
    exact orderedAnnulusClockSite_inj B j hB p q hp hq he
  · intro z hz
    obtain ⟨p,hp,he⟩ := orderedAnnulusClockSite_surj B j hB z hz
    exact ⟨p,hp,he⟩
  · intros
    rfl

end TFIMCKG
