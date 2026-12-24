module
public import TFIMCKG.OrderedAnnulusCutoffContact
public import TFIMCKG.OrderedFKCutoffAdapted

/-! Exact free cutoff law and monotonicity of the actual successful
contact event, ready for the adapted-trial bridge. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKBoundarySlice_empty_eq {E V : Type*} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (a : E → Bool) :
    fkBoundarySliceWeight (Sum.elim s Empty.elim) (Sum.elim d Empty.elim)
      (Sum.elim J Empty.elim) (a,Empty.elim) = fkFreeBondMarginal s d J a := by
  let f : E ⊕ Empty ≃ E := Equiv.sumEmpty E Empty
  have hs : s ∘ f = Sum.elim s Empty.elim := by
    funext z; rcases z with z|z
    · rfl
    · exact z.elim
  have hd : d ∘ f = Sum.elim d Empty.elim := by
    funext z; rcases z with z|z
    · rfl
    · exact z.elim
  have hJ : J ∘ f = Sum.elim J Empty.elim := by
    funext z; rcases z with z|z
    · rfl
    · exact z.elim
  have ha : a ∘ f = Sum.elim a Empty.elim := by
    funext z; rcases z with z|z
    · rfl
    · exact z.elim
  unfold fkBoundarySliceWeight
  simpa only [hs,hd,hJ,ha] using orderedFKMarginal_relabel f s d J a

theorem orderedAnnulusCutoff_pruned_eq {j M : ℕ} {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) :
    (orderedAnnulusCutoff_pruned (M:=M) hK hg w Z add).weight =
      orderedFKStrengthCut (orderedAnnulusFreshRead w Z add) (graphFKCoupling M (fun _ => K) g) := by
  funext e
  unfold orderedFKStrengthCut orderedAnnulusCutoff_pruned
  have h := orderedAnnulusFreshRead_mem w Z add e
  by_cases hZ : orderedAnnulusEdgeCore w Z e ∨ e ∈ add
  · simp [hZ,h.mpr hZ]
  · simp [hZ,mt h.mp hZ]

local instance (priority := high) orderedAnnulusAdaptedCoreDecEq (j M : ℕ) :
    DecidableEq (OrderedSquareMeshEdge j M) := Classical.decEq _

theorem orderedAnnulusLocalContact_freshSupport {j M : ℕ}
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M))
    (U V : OrderedSquareMeshVertex j M → Prop) :
    orderedFKEventSupport (orderedAnnulusFreshRead w Z add) (fun a => ∃ x y, U x ∧ V y ∧
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalContactMask w Z add a) x y) := by
  intro e he a c
  have hA : ¬orderedAnnulusEdgeCore w Z e ∧ e ∉ add := by
    exact not_or.mp (mt (orderedAnnulusFreshRead_mem w Z add e).mpr he)
  have hF (v : OrderedSquareMeshEdge j M → Bool) :
      orderedAnnulusLocalContactMask w Z add v e = false := by
    unfold orderedAnnulusLocalContactMask orderedAnnulusLocalMask orderedAnnulusMeshMask
    unfold orderedAnnulusEdgeCore at hA
    rcases hA with ⟨hN,hAdd⟩
    by_cases h : Z (graphFKSrc orderedRectBondSrc e).1 ∧ Z (graphFKDst orderedRectBondDst e).1
    · have hN' : ¬ (orderedAnnulusInset j w ((graphFKSrc orderedRectBondSrc e).1.1.val,
            (graphFKSrc orderedRectBondSrc e).1.2.val) ∧
          orderedAnnulusInset j w ((graphFKDst orderedRectBondDst e).1.1.val,
            (graphFKDst orderedRectBondDst e).1.2.val)) :=
        fun hh => hN ⟨hh,h⟩
      simp [hAdd,hN']
    · simp [hAdd,h]
  have h : orderedAnnulusLocalContactMask w Z add (Function.update a e c) =
      orderedAnnulusLocalContactMask w Z add a := by
    funext f
    by_cases hh : f=e
    · subst f; rw [hF,hF]
    · unfold orderedAnnulusLocalContactMask orderedAnnulusLocalMask orderedAnnulusMeshMask
      rw [Function.update_of_ne hh]
  change (∃ x y, U x ∧ V y ∧
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusLocalContactMask w Z add (Function.update a e c)) x y) ↔
    (∃ x y, U x ∧ V y ∧
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusLocalContactMask w Z add a) x y)
  rw [h]

theorem orderedAnnulusLocalContact_increasing {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (A : Finset (OrderedSquareMeshEdge j M))
    (U T : OrderedSquareMeshVertex j M → Prop)
    {a b : OrderedSquareMeshEdge j M → Bool} (hab : a ≤ b)
    (h : ∃ u v, U u ∧ T v ∧ fkIntrinsicConnected (graphFKSrc orderedRectBondSrc)
      (graphFKDst orderedRectBondDst) (orderedAnnulusLocalContactMask w Z A a) u v) :
    ∃ u v, U u ∧ T v ∧ fkIntrinsicConnected (graphFKSrc orderedRectBondSrc)
      (graphFKDst orderedRectBondDst) (orderedAnnulusLocalContactMask w Z A b) u v := by
  obtain ⟨u,v,hu,hv,hc⟩ := h
  exact ⟨u,v,hu,hv,fkIntrinsicConnected_mono (orderedAnnulusLocalContactMask_mono w Z A hab) hc⟩

end TFIMCKG
