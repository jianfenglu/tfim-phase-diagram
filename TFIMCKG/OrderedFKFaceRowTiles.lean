module
public import TFIMCKG.OrderedFKFaceCoverContinuum

/-! A consecutive interval of literal spatial columns is partitioned
into short horizontal tiles. The exact ceiling factor is absorbed
before applying the continuum FKG extraction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

def orderedRectRowBand {n h : ℕ} (p lo width : ℕ) : Finset (OrderedRectSite n h) :=
  Finset.univ.filter fun z => z.2.val = p ∧ lo ≤ z.1.val ∧ z.1.val < lo+width

def orderedRectRowTile {n h : ℕ} (p lo width a i : ℕ) : Finset (OrderedRectSite n h) :=
  (orderedRectRowBand (n := n) (h := h) p lo width).filter fun z =>
    lo+i*a ≤ z.1.val ∧ z.1.val < lo+(i+1)*a

def orderedRectTileCount (width a : ℕ) : ℕ := width/a+1

theorem orderedRectTileCount_mul_le {width a : ℕ} (ha : a ≤ width) :
    orderedRectTileCount width a*a ≤ 2*width := by
  unfold orderedRectTileCount
  rw [Nat.add_mul,one_mul]
  have h := Nat.div_mul_le_self width a
  omega

theorem orderedRectRowTiles_cover {n h : ℕ} (p lo width a : ℕ) (ha : 0 < a) :
    @Finset.biUnion ℕ (OrderedRectSite n h) (Classical.decEq _) (Finset.range (orderedRectTileCount width a))
      (orderedRectRowTile (n := n) (h := h) p lo width a) =
      orderedRectRowBand p lo width := by
  classical
  let : DecidableEq (OrderedRectSite n h) := Classical.decEq _
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,hz'⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hz').1
  · intro hz
    have h := (Finset.mem_filter.mp hz).2
    let v := z.1.val-lo
    have hv : v+lo = z.1.val := Nat.sub_add_cancel h.2.1
    have hvw : v < width := by omega
    let i := v/a
    have hi : i < orderedRectTileCount width a :=
      Nat.lt_succ_of_le (Nat.div_le_div_right hvw.le)
    have hl : i*a ≤ v := Nat.div_mul_le_self _ _
    have hr : v < (i+1)*a := by
      have hmod := Nat.mod_lt v ha
      have hdiv := Nat.mod_add_div v a
      rw [Nat.add_mul,one_mul]
      have hProd : a*(v/a) = i*a := Nat.mul_comm _ _
      rw [hProd] at hdiv
      omega
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
      Finset.mem_filter.mpr ⟨hz,by omega⟩⟩

/-- If the full reference strip has failure exp(-c width), one
explicit tile of width at most a has failure exp(-c a/2).
The scale comparison remains valid if the last tile is shorter. -/
theorem orderedFKRectRowTile_noCross {n h : ℕ}
    [MeasurableSpace (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSingletonClass (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    (p lo width a : ℕ) (ha : 0 < a) (hw : a ≤ width)
    (T : Finset (OrderedRectSite n h)) (mask : OrderedRectBond n h → Bool)
    (K g c : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (hc : 0 ≤ c)
    (hRef : orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g mask
      (· ∈ orderedRectRowBand p lo width) (· ∈ T) (fun _ => hK) hg.le ≤
      Real.exp (-c*(width:ℝ))) :
    ∃ i < orderedRectTileCount width a,
      orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g mask
        (· ∈ orderedRectRowTile p lo width a i) (· ∈ T) (fun _ => hK) hg.le ≤
      Real.exp (-(c/2)*(a:ℝ)) := by
  let D := Finset.range (orderedRectTileCount width a)
  let I := orderedRectRowTile (n := n) (h := h) p lo width a
  let f := Real.exp (-(c/2)*(a:ℝ))
  have hD : D.Nonempty := ⟨0,Finset.mem_range.mpr (by simp [orderedRectTileCount])⟩
  have hCard : D.card = orderedRectTileCount width a := Finset.card_range _
  have hw' : (D.card:ℝ)*(a:ℝ) ≤ 2*(width:ℝ) := by
    rw [hCard]
    exact_mod_cast orderedRectTileCount_mul_le hw
  have hPow : Real.exp (-c*(width:ℝ)) ≤ f^D.card := by
    dsimp [f]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ c/2)
    nlinarith only [h]
  let U := @Finset.biUnion ℕ (OrderedRectSite n h) (Classical.decEq _) D I
  have hU : U = orderedRectRowBand p lo width := orderedRectRowTiles_cover _ _ _ _ ha
  have hCross : orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g mask
      (· ∈ U) (· ∈ T) (fun _ => hK) hg.le ≤ f^D.card := by
    rw [hU]
    exact hRef.trans hPow
  obtain ⟨i,hi,hBest⟩ := orderedFKFaceCover_some_lowFailure_continuum
    orderedRectBondSrc orderedRectBondDst (fun _ => K) g (fun _ => hK) hg
    mask T D hD I f (Real.exp_pos _).le hCross
  exact ⟨i,Finset.mem_range.mp hi,hBest⟩

end TFIMCKG
