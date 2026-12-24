module
public import TFIMCKG.OrderedBornSeparatedContours
public import TFIMCKG.OrderedBornFourMass

/-! Counted barriers, exact seam convergence, and unconditional
separated joint cost yield the actual Born band estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

theorem orderedBorn_countedBand_of_wave_separated {V : Type*}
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
    (hWave : ∀ S : Finset (Sym2 V),(∀ e∈S,∀ f∈S,e≠f→ f∉Conf e) →
      ∀ᶠ M : ℕ in atTop,orderedFiniteWaveEventMass L b K g M
        (fun z=>∀ e∈S,e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (orderedBlockSpinLabels blocks z)).edgeSet)≤
      (q^D)^S.card) :
    orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g)
      (orderedBornBandSuccess blocks (orderedPhysicalCrossingPaths G left right))≤
      ((4*W:ℕ):ℝ)*(3*q)^(H+1)/(1-3*q) := by
  let w := orderedPhysicalBornWeight L b K g
  have hw : ∀ z,0≤w z := orderedGibbsMass_nonneg (hamiltonian_isHermitian L b K g)
  let Closed (e : Sym2 V) (z : SpinConfig (Site L)) :=
    e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (orderedBlockSpinLabels blocks z)).edgeSet
  have hSep (S : Finset (Sym2 V)) (hs : ∀ e∈S,∀ f∈S,e≠f→f∉Conf e) :
      orderedMeasuredEventMass w (fun z=>∀ e∈S,Closed e z)≤(q^D)^S.card :=
    orderedBorn_event_from_wave_upper L b K g hg _ _ (hWave S hs)
  rw [orderedBornBandBadMass_eq_event]
  exact orderedMeasured_no_signed_cross_peierls w hw G (orderedBlockSpinLabels blocks)
    left right site W H hH hL hR hSite hDisj hGrid q hq h3
    (orderedMeasured_contour_cost_of_sep_joint w hw Closed Conf D q hq (by linarith) hSelf hSym hCard hSep)

end TFIMCKG
