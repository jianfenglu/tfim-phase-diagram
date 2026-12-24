module
public import TFIMCKG.OrderedFKFaceRowTiles
public import TFIMCKG.OrderedFKRectFaceTranslate
public import TFIMCKG.OrderedFKRectFaceFailure

/-! Align the chosen reference tile with the prescribed exposed
interval, embedding the whole reference rectangle. The translation
anchor is the actual left coordinate of the chosen tile, and every
translated spatial path stays in the exposed upper region. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

def orderedRectFaceInterval {N : ℕ} (left a : ℕ) : Finset (Fin (N+1)) :=
  Finset.univ.filter fun x => left ≤ x.val ∧ x.val < left+a

theorem orderedRectFaceInterval_map {N H d : ℕ}
    (hd : d ≤ H) (left a : ℕ) :
    (orderedRectFaceInterval (N:=N) left a).map (orderedRectFaceEmbed hd) =
      orderedRectRowBand d left a := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hx).2⟩
  · intro h
    have hz := (Finset.mem_filter.mp h).2
    refine Finset.mem_map.mpr ⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.2⟩,?_⟩
    exact Prod.ext (by rfl) (Fin.ext hz.1.symm)

theorem orderedRectTileAnchor_le {lo width a i : ℕ} (hi : i < orderedRectTileCount width a) :
    lo+i*a ≤ lo+width := by
  have hi' : i ≤ width/a := Nat.le_of_lt_succ hi
  exact Nat.add_le_add_left
    ((Nat.mul_le_mul_right a hi').trans (Nat.div_mul_le_self width a)) lo

/-- Quantitative upper-row arm estimate in the prescribed interval of
the physical rectangle. Its only equilibrium premise is the actual
wide-reference-strip crossing. All interval selection, horizontal
translation, exposed-mask inclusion, and normalization are proved. -/
theorem orderedFKRectFace_upperNoContact_of_reference {n h N H : ℕ}
    [MeasurableSpace (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSingletonClass (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    [MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    (p q lo width a d left : ℕ) (ha : 0 < a) (hw : a ≤ width)
    (hd : d ≤ H) (hp : p ≤ d) (hq : q ≤ h)
    (hLeft : lo+width ≤ left) (hRight : left+n ≤ N)
    (hVertical : d-p+h ≤ H)
    (mask : OrderedRectBond n h → Bool)
    (hMask : ∀ e, mask e = true →
      p ≤ (orderedRectBondSrc e).2.val ∧ p ≤ (orderedRectBondDst e).2.val)
    (K g c : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (hc : 0 ≤ c)
    (hRef : orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g mask
      (· ∈ orderedRectRowBand p lo width) (· ∈ orderedRectRowBand q 0 (n+1)) (fun _ => hK) hg.le ≤
      Real.exp (-c*(width:ℝ))) :
    orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g
      (orderedRectFaceOldMask N H d) (· ∈ (orderedRectFaceInterval left a).map (orderedRectFaceEmbed hd))
      (· ∈ orderedRectRowBand (d-p+q) 0 (N+1)) (fun _ => hK) hg.le ≤
      Real.exp (-(c/2)*(a:ℝ)) := by
  classical
  obtain ⟨i,hi,hBest⟩ := orderedFKRectRowTile_noCross p lo width a ha hw
    (orderedRectRowBand q 0 (n+1)) mask K g c hK hg hc hRef
  have hAnchor : lo+i*a ≤ left := (orderedRectTileAnchor_le hi).trans hLeft
  let x₀ := left-(lo+i*a)
  let y₀ := d-p
  have hx : x₀+n ≤ N := (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hRight
  have hy : y₀+h ≤ H := hVertical
  let v := orderedRectTranslateSites hx hy
  have hhx : x₀+(lo+i*a) = left := Nat.sub_add_cancel hAnchor
  have hhy : y₀+p = d := Nat.sub_add_cancel hp
  have hb₁ (z : OrderedRectSite n h) (hz : z ∈ orderedRectRowTile p lo width a i) :
      v z ∈ (orderedRectFaceInterval left a).map (orderedRectFaceEmbed hd) := by
    rw [orderedRectFaceInterval_map]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hOld := (Finset.mem_filter.mp hz).2
    have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
    change y₀+z.2.val = d ∧ left ≤ x₀+z.1.val ∧ x₀+z.1.val < left+a
    rw [Nat.add_mul,one_mul] at hOld
    omega
  have hb₂ (z : OrderedRectSite n h) (hz : z ∈ orderedRectRowBand q 0 (n+1)) :
      v z ∈ orderedRectRowBand (d-p+q) 0 (N+1) := by
    apply Finset.mem_filter.mpr
    have hrow := (Finset.mem_filter.mp hz).2.1
    refine ⟨Finset.mem_univ _,?_,Nat.zero_le _,by simpa only [Nat.zero_add] using (v z).1.isLt⟩
    change y₀+z.2.val = d-p+q
    rw [hrow]
  have hObs (e : OrderedRectBond n h) (he : mask e = true) :
      orderedRectFaceOldMask N H d (orderedRectTranslateBonds hx hy e) = true := by
    have hm := hMask e he
    unfold orderedRectFaceOldMask
    apply decide_eq_true
    rw [← (orderedRectTranslate_incidence hx hy e).1,← (orderedRectTranslate_incidence hx hy e).2]
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change d ≤ y₀+(orderedRectBondSrc e).2.val
      omega
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change d ≤ y₀+(orderedRectBondDst e).2.val
      omega
  exact (orderedFKRectFaceTranslate_noCross_continuum hx hy mask
    (orderedRectFaceOldMask N H d)
    (· ∈ orderedRectRowTile p lo width a i) (· ∈ orderedRectRowBand q 0 (n+1)) _ _
    hb₁ hb₂ hObs K g hK hg).trans hBest

end TFIMCKG
