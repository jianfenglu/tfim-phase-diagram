module
public import TFIMCKG.OrderedAnnulusAmbientContact

/-! Lift the literal physical joining patch into the ambient graph plus
arbitrary extra fixed wire edges. The event is still an intrinsic masked
connection. Only the local monotone event is compared across boundaries. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 800000

local instance (priority := high) orderedAnnulusWireContactAmbientDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusContact_ambientWireTrial {N H cx cy n h j M w p l pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (F : OrderedAnnulusFit N H cx cy j)
    (sW dW : G → OrderedAnnulusRectVertex N H M) (JW : G → ℝ) (hJW : ∀ f, 0≤JW f)
    (hj : 0 < j) (hl : l < 2*j)
    (hp₀_1 : 0 < orderedAnnulusFaceOffset j p) (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw₀ : 1 < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (U T : OrderedSquareMeshVertex j M → Prop) (I₁ I₂ : Finset (Fin (M+1)))
    (hU : ∀ t ∈ I₁, U (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p)
      (orderedAnnulusFaceOffset j p) 0,t))
    (hT : ∀ t ∈ I₂, T (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j (p+l))
      (orderedAnnulusFaceOffset j (p+l)) 0,t))
    (r ζ : ℝ) (hζ : 0 ≤ ζ) (hr : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :

    let Z := orderedAnnulusLocalFootprint j w p l (pad+step+n)
    let a := orderedAnnulusFaceOffset j p
    let b := orderedAnnulusFaceOffset j (p+l)
    let q₀ := orderedAnnulusFaceIndex j p
    let q₁ := orderedAnnulusFaceIndex j (p+l)
    let e₀ := orderedAnnulusInwardBond j q₀ a (Nat.mod_lt _ (by omega))
    let e₁ := orderedAnnulusInwardBond j q₁ b (Nat.mod_lt _ (by omega))
    let S₁ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₀ I₁
    let S₂ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₁ I₂
    let f := (orderedAnnulusAmbientBonds M F).trans (Function.Embedding.inl (β:=G))
    Disjoint S₁ S₂ →
    orderedFKUniformTrial (Sum.elim (graphFKSrc (@orderedRectBondSrc N H)) sW)
      (Sum.elim (graphFKDst (@orderedRectBondDst N H)) dW)
      (Sum.elim (graphFKCoupling M (fun _ => K) g) JW) ((orderedAnnulusFreshRead w Z (S₁ ∪ S₂)).map f)
      (fun ω => ∃ u v, U u ∧ T v ∧
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusLocalContactMask w Z (S₁ ∪ S₂) (ω ∘ f)) u v)
      (orderedAnnulusJoinPrefactor K g ζ w pad step (y₀+y.val) *
        ((I₁.card:ℝ)/((M:ℝ)+1)) * ((I₂.card:ℝ)/((M:ℝ)+1)) * Real.exp (-ζ*(l:ℝ))) := by
  intro Z a b q₀ q₁ e₀ e₁ S₁ S₂ f hDis
  let E := OrderedSquareMeshEdge j M
  let V := OrderedSquareMeshVertex j M
  let src : E → V := graphFKSrc orderedRectBondSrc
  let dst : E → V := graphFKDst orderedRectBondDst
  let P (ω : E → Bool) := ∃ u v, U u ∧ T v ∧
    fkIntrinsicConnected src dst (orderedAnnulusLocalContactMask w Z (S₁ ∪ S₂) ω) u v
  let cut := orderedAnnulusCutoff_pruned (M:=M) hK hg w Z (S₁ ∪ S₂)
  let J₀ := orderedAnnulusCutoffSum cut (Empty.elim : Empty → ℝ)
  have hWeights (ω : E → Bool) :
      fkBoundarySliceWeight (orderedAnnulusRectSrc (Empty.elim : Empty → V))
        (orderedAnnulusRectDst (Empty.elim : Empty → V)) J₀ (ω,Empty.elim) =
        fkFreeBondMarginal src dst cut.weight ω :=
    orderedFKBoundarySlice_empty_eq src dst cut.weight ω
  have hZ : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc (Empty.elim : Empty → V)) (orderedAnnulusRectDst (Empty.elim : Empty → V)) J₀)
      (Empty.elim : Empty → Bool) := by
    unfold finiteSlicePartition
    simp only [hWeights]
    exact fkFreePartition_pos src dst cut.weight cut.nonneg
  have hRate := orderedAnnulusContactJoin_cutoff hj hl hp₀_1 hp₁ hpad hstep hy₀ hy hw₀ hw
    x₁ x₂ y hStep hleft hright K g hK hg cut rfl
    (Empty.elim : Empty → V) (Empty.elim : Empty → V) (Empty.elim : Empty → ℝ)
    (fun e => e.elim) Empty.elim hZ U T I₁ I₂ hU hT r ζ hζ hr hRef hDis (by intro e he; exact he)
  have hCut : (orderedAnnulusJoinPrefactor K g ζ w pad step (y₀+y.val) *
        ((I₁.card:ℝ)/((M:ℝ)+1)) * ((I₂.card:ℝ)/((M:ℝ)+1)) * Real.exp (-ζ*(l:ℝ))) ≤
      orderedFKWeightedEvent (fkFreeBondMarginal src dst cut.weight) P := by
    have h := orderedAnnulusJoinPrefactor_exact K g ζ ((I₁.card:ℝ)/((M:ℝ)+1))
      ((I₂.card:ℝ)/((M:ℝ)+1)) w pad step (y₀+y.val) l
    rw [← h]
    have hF : (fun ω : E → Bool => fkBoundarySliceWeight
        (orderedAnnulusRectSrc (Empty.elim : Empty → V)) (orderedAnnulusRectDst (Empty.elim : Empty → V))
        J₀ (ω,Empty.elim)) = fkFreeBondMarginal src dst cut.weight := funext hWeights
    rwa [hF] at hRate
  have hS : orderedFKEventSupport (orderedAnnulusFreshRead w Z (S₁ ∪ S₂)) P :=
    orderedAnnulusLocalContact_freshSupport w Z (S₁ ∪ S₂) U T
  have hCutEq : cut.weight = orderedFKStrengthCut (orderedAnnulusFreshRead w Z (S₁ ∪ S₂))
      (graphFKCoupling M (fun _ => K) g) := orderedAnnulusCutoff_pruned_eq hK hg w Z (S₁ ∪ S₂)
  rw [hCutEq] at hCut
  let S := Sum.elim (graphFKSrc (@orderedRectBondSrc N H)) sW
  let D := Sum.elim (graphFKDst (@orderedRectBondDst N H)) dW
  let Q : OrderedAnnulusRectEdge N H M ⊕ G → ℝ := Sum.elim (graphFKCoupling M (fun _ => K) g) JW
  have hQ (e : OrderedAnnulusRectEdge N H M ⊕ G) : 0≤Q e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJW e
  have hInc (z : OrderedSquareMeshEdge j M) :
      (orderedAnnulusAmbientSites M F (src z) = S (f z) ∧
        orderedAnnulusAmbientSites M F (dst z) = D (f z)) ∨
      (orderedAnnulusAmbientSites M F (src z) = D (f z) ∧
        orderedAnnulusAmbientSites M F (dst z) = S (f z)) :=
    Or.inl (orderedAnnulusAmbient_incidence M F z)
  have hJ (z : OrderedSquareMeshEdge j M) : graphFKCoupling M (fun _ => K) g z=Q (f z) :=
    orderedAnnulusAmbient_strength M F K g z
  apply orderedFKUniformTrial_ambient_of_cutoff (orderedAnnulusAmbientSites M F) f
    src dst S D (graphFKCoupling M (fun _ => K) g) Q hQ hInc hJ _ P hS _ _ hCut
  intro a b h
  exact orderedAnnulusLocalContact_increasing w Z (S₁ ∪ S₂) U T h

end TFIMCKG
