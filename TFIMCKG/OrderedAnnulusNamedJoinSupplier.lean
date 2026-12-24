module
public import TFIMCKG.OrderedAnnulusMeasuredJoinTrial
public import TFIMCKG.OrderedAnnulusPhysicalAttachment

/-! A single reference crossing furnishes every required measured
pair trial at a stage, with the same compact support and constant.
The proof still needs the promised physical reference crossing. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusJoinWitness_symm {N H cx cy j M width : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (w a : OrderedAnnulusRectEdge N H M → Bool)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) :
    orderedAnnulusJoinWitness fit width w a k k' →
      orderedAnnulusJoinWitness fit width w a k' k := by
  rintro ⟨x,y,hx,hy,hConn⟩
  exact ⟨y,x,hy,hx,Relation.EqvGen.symm _ _ hConn⟩

def orderedAnnulusMeasuredJoinTrial_lower {N H cx cy j M width p l d : ℕ}
    {fit : OrderedAnnulusFit N H cx cy j} {w : OrderedAnnulusRectEdge N H M → Bool}
    {K g q q' : ℝ} (hK : 0≤K) (hg : 0<g) (h : q≤q')
    {k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)}
    (J : OrderedAnnulusMeasuredJoinTrial fit w width p l d K g q' k k') :
    OrderedAnnulusMeasuredJoinTrial fit w width p l d K g q k k' where
  support := J.support
  event := J.event
  footprint := J.footprint
  fresh := J.fresh
  measured := J.measured
  trial := orderedFKUniformTrial_lower_rate _ _ _
    (graphFKCoupling_nonneg M _ g hg (fun _ => hK)) _ _ h J.trial
  wireTrial := by
    intro G _ sW dW JW hJW
    have hQ (e : OrderedAnnulusRectEdge N H M ⊕ G) :
        0≤Sum.elim (graphFKCoupling M (fun _ => K) g) JW e := by
      rcases e with e|e
      · exact graphFKCoupling_nonneg M _ g hg (fun _ => hK) e
      · exact hJW e
    exact orderedFKUniformTrial_lower_rate _ _ _ hQ _ _ h (J.wireTrial sW dW JW hJW)
  connects := J.connects

def OrderedAnnulusNamedJoinSupplier {N H cx cy j M : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j)
    (w : OrderedAnnulusRectEdge N H M → Bool)
    (width d D : ℕ) (K g b ζ : ℝ) : Prop :=
  ∀ p l, l≤D → 0<orderedAnnulusFaceOffset j p → 0<orderedAnnulusFaceOffset j (p+l) →
    ∀ k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w),
      k≠k' →
      Nonempty (OrderedAnnulusMeasuredJoinTrial fit w width p l d K g
        (b*orderedAnnulusMeasuredVolume fit w p k*orderedAnnulusMeasuredVolume fit w (p+l) k'*
          Real.exp (-ζ*(l:ℝ))) k k')

theorem orderedAnnulus_namedJoinSupply_of_reference {N H cx cy n h j M width pad step y₀ D : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (hj : 0<j) (hD : D<2*j)
    (hpad : pad+pad≤2*j) (hStep₀ : 0<step)
    (hy₀ : 0<y₀) (hy : y₀+h<width) (hw₀ : 1<width) (hw : width≤j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val=x₁.val+step) (hleft : x₁.val<pad) (hright : n<x₁.val+pad)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (r ζ : ℝ) (hζ : 0≤ζ) (hr : Real.exp (-ζ*(step:ℝ))≤r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0)))
    (w : OrderedAnnulusRectEdge N H M → Bool) :
    OrderedAnnulusNamedJoinSupplier fit w width (pad+step+n) D K g
      (min 1 (orderedAnnulusJoinPrefactor K g ζ width pad step (y₀+y.val))) ζ := by
  intro p l hL hp hq k k' hNe
  obtain ⟨J⟩ := orderedAnnulusMeasuredJoinTrial_make fit hj (hL.trans_lt hD) hp hq hpad hStep₀
    hy₀ hy hw₀ hw x₁ x₂ y hStep hleft hright K g hK hg w k k' hNe r ζ hζ hr hRef
  have hx : 0≤orderedAnnulusMeasuredVolume fit w p k :=
    (orderedAnnulusClockVolume_mem_Icc M _ p k).1
  have hy' : 0≤orderedAnnulusMeasuredVolume fit w (p+l) k' :=
    (orderedAnnulusClockVolume_mem_Icc M _ (p+l) k').1
  have hRate := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ)
      (orderedAnnulusJoinPrefactor K g ζ width pad step (y₀+y.val))) hx) hy')
    (Real.exp_nonneg (-ζ*(l:ℝ)))
  exact ⟨orderedAnnulusMeasuredJoinTrial_lower hK hg hRate J⟩

theorem orderedAnnulusMeasuredJoin_fresh_ambient {N H cx cy j M width p l d : ℕ}
    {fit : OrderedAnnulusFit N H cx cy j} {w : OrderedAnnulusRectEdge N H M → Bool}
    {K g q : ℝ}
    {k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)}
    (J : OrderedAnnulusMeasuredJoinTrial fit w width p l d K g q k k')
    (e : OrderedAnnulusRectEdge N H M) (he : e∈J.support.map (orderedAnnulusAmbientBonds M fit)) :
    ¬(j≤orderedAnnulusSiteRadius (cx,cy) (graphFKSrc orderedRectBondSrc e).1 ∧
      j≤orderedAnnulusSiteRadius (cx,cy) (graphFKDst orderedRectBondDst e).1) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
  have h := J.fresh a ha
  obtain ⟨hs,hd⟩ := orderedAnnulusAmbient_incidence M fit a
  intro hh
  rw [← hs,← hd,orderedAnnulusAmbient_radius,orderedAnnulusAmbient_radius] at hh
  apply h
  change ¬orderedAnnulusSpatialInterior (graphFKSrc orderedRectBondSrc a).1 ∧
    ¬orderedAnnulusSpatialInterior (graphFKDst orderedRectBondDst a).1
  rw [orderedAnnulusLocalInterior_radius_lt,orderedAnnulusLocalInterior_radius_lt]
  exact ⟨Nat.not_lt_of_ge hh.1,Nat.not_lt_of_ge hh.2⟩

end TFIMCKG
