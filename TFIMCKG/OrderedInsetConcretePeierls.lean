module
public import TFIMCKG.OrderedInsetBandRectangleChart
public import TFIMCKG.OrderedConcreteInsetBandScale
public import TFIMCKG.OrderedBornCountedWaveBand
public import TFIMCKG.OrderedBandContinuationCalculus

/-! Literal individually measured inset bands and their exponential
Born cost from separated joint edge bounds. The latter are on the
same finite comparison graph, before the Trotter limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

def orderedInsetStripGraph (w : ℕ) (axis j : Bool) : SimpleGraph (OrderedMeasuredBoard (4*w)) :=
  orderedBandInducedGraph (tfimCutGraph (4*w) .free) (orderedInsetBandPred axis w (3*w) j)

def orderedInsetStripFace (w : ℕ) (axis j : Bool) (u : ℕ)
    (x : OrderedMeasuredBoard (4*w)) : Prop :=
  (orderedPhysicalAxis (!axis) x).val=u∧orderedInsetBandPred axis w (3*w) j x

def orderedInsetActualBand (w : ℕ) (axis j : Bool) : Set (Set (OrderedMeasuredBoard (4*w))) :=
  if axis then orderedInsetVerticalBand (4*w) w (3*w) j
  else orderedInsetHorizontalBand (4*w) w (3*w) j

theorem orderedInsetStrip_paths_in_band (w : ℕ) (axis j : Bool) :
    orderedPhysicalCrossingPaths (orderedInsetStripGraph w axis j) (orderedInsetStripFace w axis j 0)
      (orderedInsetStripFace w axis j (4*w-1)) ⊆ orderedInsetActualBand w axis j := by
  cases axis
  · exact orderedInset_horizontal_crossing_in_band (4*w) w (3*w) j
  · exact orderedInset_vertical_crossing_in_band (4*w) w (3*w) j

theorem orderedInsetStrip_grid (w : ℕ) (hw : 0<w) (axis j : Bool)
    (e : OrderedPrimalBondKey) (he : orderedPrimalLabelFits (4*w-1) (w-1) e) :
    orderedPrimalPhysicalKeyEdge (orderedInsetBandChart w hw axis j) e∈
      (orderedInsetStripGraph w axis j).edgeSet := by
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · change x<4*w-1∧y≤w-1 at he
    exact orderedInsetBandChart_adjacent w hw axis j (x,y) (x+1,y)
      ⟨he.1.le,he.2⟩ ⟨he.1,he.2⟩ (Or.inl ⟨rfl,rfl⟩)
  · change x≤4*w-1∧y<w-1 at he
    exact orderedInsetBandChart_adjacent w hw axis j (x,y) (x,y+1)
      ⟨he.1,he.2.le⟩ ⟨he.1,he.2⟩ (Or.inr ⟨rfl,rfl⟩)

def OrderedInsetBandSeparatedWave (L : ℕ) (b : Boundary) (K g : ℝ)
    (B w o : ℕ) (q : ℝ) (D : ℕ) (Conf : Sym2 (OrderedMeasuredBoard (4*w))→Finset (Sym2 (OrderedMeasuredBoard (4*w))))
    (axis j : Bool) : Prop :=
  ∀ S : Finset (Sym2 (OrderedMeasuredBoard (4*w))),
    (∀ e∈S,∀ f∈S,e≠f→f∉Conf e) →
    ∀ᶠ M : ℕ in atTop,orderedFiniteWaveEventMass L b K g M
      (fun z=>∀ e∈S,e∈(orderedInsetStripGraph w axis j).edgeSet ∧
        e∉(orderedMeasuredOpenGraph (orderedInsetStripGraph w axis j)
          (orderedBlockSpinLabels (orderedMeasuredBlock L B (4*w) o) z)).edgeSet)≤(q^D)^S.card

def orderedInsetBandBornBad (L : ℕ) (b : Boundary) (K g : ℝ)
    (B w o : ℕ) (axis j : Bool) : ℝ :=
  orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g)
    (orderedBornBandSuccess (orderedMeasuredBlock L B (4*w) o) (orderedInsetActualBand w axis j))

def orderedInsetStrip_Born_mono
    (L : ℕ) (b : Boundary) (K g : ℝ) (B w o : ℕ) (axis j : Bool) :=
  orderedBornBandBadMass_restrict (hamiltonian_isHermitian L b K g)
    (orderedMeasuredBlock L B (4*w) o) _ _ (orderedInsetStrip_paths_in_band w axis j)

theorem orderedBorn_countedBand_of_wave_separated_in {V : Type*}
    (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (blocks : V→Finset (Site L)) (G : SimpleGraph V)
    (left right : V→Prop) (site : ℕ→ℕ→V) (W H : ℕ) (hH : 0<H)
    (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hSite : Set.InjOn (fun p : ℕ×ℕ=>site p.1 p.2) (orderedPrimalRectSites W H))
    (hDisj : ∀ x,left x→¬right x)
    (hGrid : ∀ e,orderedPrimalLabelFits W H e→ orderedPrimalPhysicalKeyEdge site e∈G.edgeSet)
    (Conf : Sym2 V→Finset (Sym2 V)) (D : ℕ) (q : ℝ) (hq : 0≤q) (h3 : 3*q<1)
    (hSelf : ∀ e,e∈Conf e) (hSym : ∀ e f,e∈Conf f↔f∈Conf e)
    (hCard : ∀ e,(Conf e).card≤D)
    (paths : Set (Set V)) (hIn : orderedPhysicalCrossingPaths G left right⊆paths)
    (base : ℕ) (hBase : H+1=base)
    (hWave : ∀ S : Finset (Sym2 V),(∀ e∈S,∀ f∈S,e≠f→ f∉Conf e) →
      ∀ᶠ M : ℕ in atTop,orderedFiniteWaveEventMass L b K g M
        (fun z=>∀ e∈S,e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (orderedBlockSpinLabels blocks z)).edgeSet)≤
      (q^D)^S.card) :
    orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g)
      (orderedBornBandSuccess blocks paths)≤
      ((4*W:ℕ):ℝ)*(3*q)^base/(1-3*q) := by
  let w := orderedPhysicalBornWeight L b K g
  have hw : ∀ z,0≤w z := orderedGibbsMass_nonneg (hamiltonian_isHermitian L b K g)
  let Closed (e : Sym2 V) (z : SpinConfig (Site L)) :=
    e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (orderedBlockSpinLabels blocks z)).edgeSet
  have hSep (S : Finset (Sym2 V)) (hs : ∀ e∈S,∀ f∈S,e≠f→f∉Conf e) :
      orderedMeasuredEventMass w (fun z=>∀ e∈S,Closed e z)≤(q^D)^S.card :=
    orderedBorn_event_from_wave_upper L b K g hg _ _ (hWave S hs)
  let bad := fun z : SpinConfig (Site L) => z ∉ orderedBornBandSuccess blocks paths
  have hSub (z : SpinConfig (Site L)) (hz : bad z) :
      ¬∃ P∈orderedPhysicalCrossingPaths G left right,∃ s,monochromaticPath (orderedBlockSpinLabels blocks z) P s := by
    rintro ⟨P,hP,sign,hS⟩
    exact hz ⟨P,hIn hP,sign,hS⟩
  rw [orderedBornBandBadMass_eq_event]
  have hCost := orderedMeasured_no_signed_cross_peierls w hw G (orderedBlockSpinLabels blocks)
    left right site W H hH hL hR hSite hDisj hGrid q hq h3
    (orderedMeasured_contour_cost_of_sep_joint w hw Closed Conf D q hq (by linarith) hSelf hSym hCard hSep)
  rw [hBase] at hCost
  refine le_trans ?_ hCost
  apply orderedMeasuredEventMass_mono w hw
  exact hSub

def orderedInset_concreteBand_Born_of_wave
    (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g) (B w o : ℕ) (hw : 2≤w)
    (q : ℝ) (hq : 0≤q) (h3 : 3*q<1) (D : ℕ)
    (Conf : Sym2 (OrderedMeasuredBoard (4*w))→Finset (Sym2 (OrderedMeasuredBoard (4*w))))
    (hSelf : ∀ e,e∈Conf e) (hSym : ∀ e f,e∈Conf f↔f∈Conf e)
    (hCard : ∀ e,(Conf e).card≤D) (axis j : Bool)
    (hWave : OrderedInsetBandSeparatedWave L b K g B w o q D Conf axis j) :=
  let W := 4*w-1
  let H := w-1
  let G := orderedInsetStripGraph w axis j
  let U := orderedInsetStripFace w axis j 0
  let V := orderedInsetStripFace w axis j W
  let blocks := orderedMeasuredBlock L B (4*w) o
  let x := orderedInsetBandChart w (by omega : 0<w) axis j
  have hU : ∀ y≤H,U (x 0 y) := by
    intro y hy
    exact ⟨(orderedInsetBandChart_coordinates _ _ _ _ _ _ (by omega) hy).1,
      orderedInsetBandChart_fits _ _ _ _ _ _ (by omega) hy⟩
  have hV : ∀ y≤H,V (x W y) := by
    intro y hy
    exact ⟨(orderedInsetBandChart_coordinates _ _ _ _ _ _ le_rfl hy).1,
      orderedInsetBandChart_fits _ _ _ _ _ _ le_rfl hy⟩
  have hUV : ∀ p,U p→¬V p := by
    intro p h₀ h₁
    have h := h₀.1.symm.trans h₁.1
    change 0=4*w-1 at h
    omega
  orderedBorn_countedBand_of_wave_separated_in L b K g hg blocks G U V x W H
    (show 0<H by unfold H; omega) hU hV (orderedInsetBandChart_injective w _ axis j)
    hUV (orderedInsetStrip_grid w _ axis j) Conf D q hq h3 hSelf hSym hCard
    (orderedInsetActualBand w axis j) (orderedInsetStrip_paths_in_band w axis j)
    w (by unfold H; omega) hWave

end TFIMCKG
