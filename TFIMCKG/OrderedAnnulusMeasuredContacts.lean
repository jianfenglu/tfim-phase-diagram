module
public import TFIMCKG.OrderedAnnulusTestFamily
public import TFIMCKG.OrderedAnnulusDeathRate

/-! The exact measured contact data of an exposed cluster label:
perimeter coordinates, whole-clock coverage, and the finite mesh
time masses used by the three stopping tests. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X L : Type*}

def orderedAnnulusClockWindow (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) : Finset (Fin (M+1)) :=
  Finset.univ.filter fun t => label (x,t)=i

def orderedAnnulusClockVolume (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) : ℝ :=
  ((orderedAnnulusClockWindow M label x i).card:ℝ)/((M:ℝ)+1)

theorem orderedAnnulusClockWindow_mem (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) (t : Fin (M+1)) :
    t ∈ orderedAnnulusClockWindow M label x i ↔ label (x,t)=i := by
  simp [orderedAnnulusClockWindow]

theorem orderedAnnulusClockWindow_disjoint (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) {i j : L} (h : i ≠ j) :
    Disjoint (orderedAnnulusClockWindow M label x i) (orderedAnnulusClockWindow M label x j) := by
  apply Finset.disjoint_left.mpr
  intro t hi hj
  exact h (((orderedAnnulusClockWindow_mem M label x i t).mp hi).symm.trans
    ((orderedAnnulusClockWindow_mem M label x j t).mp hj))

theorem orderedAnnulusClockVolume_mem_Icc (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) : orderedAnnulusClockVolume M label x i ∈ Set.Icc 0 1 :=
  orderedAnnulus_meshWindowFraction_mem_Icc M _

theorem orderedAnnulusClockVolume_pos_iff (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) : 0 < orderedAnnulusClockVolume M label x i ↔
      ∃ t, label (x,t)=i := by
  unfold orderedAnnulusClockVolume
  have hM : (0:ℝ)<(M:ℝ)+1 := by positivity
  rw [div_pos_iff_of_pos_right hM, Nat.cast_pos, Finset.card_pos]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(orderedAnnulusClockWindow_mem M label x i t).mp h⟩,
    fun ⟨t,h⟩ => ⟨t,(orderedAnnulusClockWindow_mem M label x i t).mpr h⟩⟩

theorem orderedAnnulusClockVolume_full (M : ℕ) (label : X × Fin (M+1) → L)
    (x : X) (i : L) (h : ∀ t, label (x,t)=i) :
    orderedAnnulusClockVolume M label x i = 1 := by
  have hU : orderedAnnulusClockWindow M label x i = Finset.univ := by
    ext t
    simp [orderedAnnulusClockWindow_mem,h t]
  unfold orderedAnnulusClockVolume
  rw [hU, Finset.card_univ,Fintype.card_fin]
  have hM : (0:ℝ)<(M:ℝ)+1 := by positivity
  push_cast
  exact div_self hM.ne'

theorem orderedAnnulusFullRod_volume {E V : Type*} {M : ℕ} (s d : E → V)
    (a : GraphFKEdge V E M → Bool) (x : V)
    (hx : orderedMeshClearColumn a x) :
    let q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) a
    orderedAnnulusClockVolume M (Quotient.mk q) x (Quotient.mk q (x,0)) = 1 := by
  dsimp only
  apply orderedAnnulusClockVolume_full
  intro t
  exact Quotient.sound (Relation.EqvGen.symm _ _ (orderedMeshClearColumn_seam s d a x hx t))

theorem orderedAnnulusOldClearRod_active_volume {E V : Type*} [Fintype V] {M : ℕ}
    (s d : E → V) (a : GraphFKEdge V E M → Bool) (Source Front : GraphFKVertex V M → Prop)
    (x : V) (t : Fin (M+1)) (hFront : Front (x,t))
    (hx : orderedMeshClearColumn a x)
    (hSource : ∃ y, Source y ∧ fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) a y (x,t)) :
    let q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) a
    ∃ k ∈ orderedAnnulusActiveLabels (graphFKSrc s) (graphFKDst d) a Source Front,
      orderedAnnulusClockVolume M (Quotient.mk q) x k=1 := by
  dsimp only
  let q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) a
  let k := Quotient.mk q (x,0)
  refine ⟨k,?_,orderedAnnulusFullRod_volume s d a x hx⟩
  obtain ⟨y,hy,hyx⟩ := hSource
  apply (orderedAnnulusActiveLabels_mem (graphFKSrc s) (graphFKDst d) a Source Front k).mpr
  have ht := orderedMeshClearColumn_seam s d a x hx t
  exact ⟨y,(x,t),hy,hFront,hyx,Quotient.sound (Relation.EqvGen.trans _ _ _ hyx
    (Relation.EqvGen.symm _ _ ht))⟩

/-- Measured qualification is by time-cell mass, not number of rods.
A nonregular cluster has a disjoint window from every full-clock
partner at the same spatial contact, including the formal zero case. -/
theorem orderedAnnulusNonregular_pair_window {M : ℕ}
    (label : X × Fin (M+1) → L) (x y : X) (i j : L) (u : ℝ)
    (hNR : ∀ z, orderedAnnulusClockVolume M label z i < u)
    (hu : u ≤ 1) (hFull : orderedAnnulusClockVolume M label y j=1) :
    i ≠ j ∧ (x=y → Disjoint (orderedAnnulusClockWindow M label x i)
      (orderedAnnulusClockWindow M label y j)) := by
  have hij : i ≠ j := by
    intro hj
    subst j
    have h := hNR y
    rw [hFull] at h
    linarith
  exact ⟨hij,fun h => h ▸ orderedAnnulusClockWindow_disjoint M label x hij⟩

end TFIMCKG
