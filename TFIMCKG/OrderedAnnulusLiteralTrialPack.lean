module
public import TFIMCKG.OrderedAnnulusPerProfileChoices
public import TFIMCKG.OrderedAnnulusThreeTestFamily

/-! Rates with the actual measured windows: p1 from the two
qualifying volumes, p2 from the inward total, p3 from all positive
contacts and their witnesses. These are small per-label interfaces. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedAnnulusLiteralDeathSupport (B j M : ℕ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) :
    Finset (OrderedAnnulusRectEdge (2*B) (2*B) M) :=
  let s := @orderedRectBondSrc (2*B) (2*B)
  let d := @orderedRectBondDst (2*B) (2*B)
  let R := fun z : OrderedRectSite (2*B) (2*B) => j≤orderedAnnulusSiteRadius (B,B) z
  let L := Quotient.mk (fkClusterSetoid (graphFKSrc s) (graphFKDst d) w)
  orderedAnnulusDyingSupport M (orderedAnnulusCrossBonds s d R)
    (orderedAnnulusMeasuredDeathWindow M s d R L k)

theorem orderedAnnulusLiteralDeath_rate (B j M : ℕ) (hB : j≤B) (hj : 0<j)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w)
    (hv : orderedAnnulusLiteralContactMass B j M hB w k≤1) :
    let C := orderedAnnulusLiteralDeathSupport B j M w k
    orderedFKUniformTrial (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) C (orderedFKAllValue C false) (Real.exp (-2*K)) := by
  have hv' := orderedAnnulusLiteralContactMass_eq_inward B j M hB hj w k
  have h := orderedAnnulusMeasuredDeath_trial M (@orderedRectBondSrc (2*B) (2*B))
    (@orderedRectBondDst (2*B) (2*B))
    (fun z => j≤orderedAnnulusSiteRadius (B,B) z) (Quotient.mk _) k K g hK hg
    (hv'.symm.le.trans hv)
  exact h

theorem orderedAnnulusLiteralDeath_fresh (B j M : ℕ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w) (e : OrderedAnnulusRectEdge (2*B) (2*B) M)
    (he : e∈orderedAnnulusLiteralDeathSupport B j M w k) :
    ¬(orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M e) ∧
      orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M e)) :=
  orderedAnnulusMeasuredDeath_fresh M _ _ _ _ _ e he

theorem orderedAnnulusLiteralDeath_first (B j M : ℕ)
    (w a : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w)
    (hOK : orderedFKAllValue (orderedAnnulusLiteralDeathSupport B j M w k) false a)
    (e : OrderedAnnulusRectEdge (2*B) (2*B) M)
    (x y : OVS B M) (hx : orderedAnnulusSquareR B M j x) (hy : ¬orderedAnnulusSquareR B M j y)
    (hI : (orderedAnnulusSquareS B M e=x ∧ orderedAnnulusSquareD B M e=y) ∨
      (orderedAnnulusSquareD B M e=x ∧ orderedAnnulusSquareS B M e=y))
    (hLabel : Quotient.mk (fkClusterSetoid (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M) w) x=k) :
    a e=false :=
  orderedAnnulusMeasuredDeath_closed M _ _ _ _ _ a hOK e x y hx hy hI hLabel

theorem orderedAnnulusMeasured_regular_rate {N H cx cy j M width p l d : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j)
    (w : OrderedAnnulusRectEdge N H M → Bool)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w))
    (K g b ζ u : ℝ) (hK : 0≤K) (hg : 0<g) (hb : 0≤b) (hζ : 0≤ζ) (hu : 0≤u)
    (D : ℕ) (hl : l≤D)
    (hx : u≤orderedAnnulusMeasuredVolume fit w p k)
    (hy : u≤orderedAnnulusMeasuredVolume fit w (p+l) k')
    (J : OrderedAnnulusMeasuredJoinTrial fit w width p l d K g
      (b*orderedAnnulusMeasuredVolume fit w p k*orderedAnnulusMeasuredVolume fit w (p+l) k'*
      Real.exp (-ζ*(l:ℝ))) k k') :
    orderedFKUniformTrial (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (graphFKCoupling M (fun _ => K) g) (J.support.map (orderedAnnulusAmbientBonds M fit)) J.event
      (b*u*u*Real.exp (-ζ*(D:ℝ))) := by
  apply orderedFKUniformTrial_lower_rate _ _ _ (graphFKCoupling_nonneg M _ g hg (fun _ => hK)) _ _ _ J.trial
  have hE : Real.exp (-ζ*(D:ℝ)) ≤ Real.exp (-ζ*(l:ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hl) (neg_nonpos.mpr hζ)
  have hy₀ : 0≤orderedAnnulusMeasuredVolume fit w (p+l) k' := hu.trans hy
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hb) hy hu (mul_nonneg hb (hu.trans hx)))
    hE (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hb (hu.trans hx)) hy₀)

end TFIMCKG
