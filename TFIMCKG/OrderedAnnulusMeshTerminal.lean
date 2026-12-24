module
public import TFIMCKG.OrderedAnnulusMeshUniquenessReduction
public import TFIMCKG.OrderedAnnulusAmbientSuccess

/-! The actual masked two-arm event implies at least two active
labels in the last recorded exposed frontier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*} [Fintype V]

theorem orderedAnnulusMeshTwoArm_terminal {M : ℕ} (s d : E → V) (H : E → Bool)
    (A B : V → Prop) (R Front : GraphFKVertex V M → Prop)
    (hB : ∀ u, B u.1 → R u) (hA : ∀ u, A u.1 → ¬R u)
    (a : GraphFKEdge V E M → Bool)
    (hCross : ∀ e u v, a e=true → R u → ¬R v →
      ((graphFKSrc s e=u ∧ graphFKDst d e=v) ∨
       (graphFKDst d e=u ∧ graphFKSrc s e=v)) → Front u) :
    orderedMeshTwoArmFailure s d H A B a →
      2 ≤ (orderedAnnulusActiveLabels (graphFKSrc s) (graphFKDst d)
        (orderedAnnulusRegionMask (graphFKSrc s) (graphFKDst d) R a) (fun u => B u.1) Front).card := by
  have hMask : maskedGraphMesh H a ≤ a := by
    intro e
    rcases e with ⟨e,t⟩|⟨u,t⟩
    · change (H e && a (.inl (e,t))) ≤ a (.inl (e,t))
      cases H e <;> simp
    · rfl
  rintro ⟨x,y,u,v,hx,hy,hu,hv,hxy,huv,hbad⟩
  by_contra hh
  have hyx := (fkIntrinsicConnected_mono hMask hxy).symm
  have hvu := (fkIntrinsicConnected_mono hMask huv).symm
  have h₁ := orderedAnnulus_singleActive_joins (graphFKSrc s) (graphFKDst d)
    R a (fun z => B z.1) Front hB hCross (by omega) hy hv (hA x hx) (hA u hu) hyx hvu
  have h₂ := fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le (graphFKSrc s) (graphFKDst d) R a) h₁
  exact hbad (Relation.EqvGen.trans _ _ _ hyx.symm (Relation.EqvGen.trans _ _ _ h₂ hvu))

theorem orderedAnnulusMeshTwoArm_squareTerminal {N H M : ℕ}
    (c : ℕ × ℕ) (r j n : ℕ) (hrj : r<j) (hjn : j≤n)
    (mask : OrderedRectBond N H → Bool) (a : OrderedAnnulusRectEdge N H M → Bool) :
    let A := fun u : OrderedRectSite N H => orderedAnnulusSiteRadius c u≤r
    let B := fun u : OrderedRectSite N H => orderedAnnulusSiteRadius c u=n
    let R := fun u : OrderedAnnulusRectVertex N H M => j≤orderedAnnulusSiteRadius c u.1
    let F := fun u : OrderedAnnulusRectVertex N H M => orderedAnnulusNoncorner c j u.1
    orderedMeshTwoArmFailure orderedRectBondSrc orderedRectBondDst mask A B a →
      2 ≤ (orderedAnnulusActiveLabels (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusRegionMask (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) R a)
          (fun u => B u.1) F).card := by
  dsimp only
  apply orderedAnnulusMeshTwoArm_terminal
  · intro u hu
    omega
  · intro u hu
    omega
  · intro e u v _ hu hv hInc
    have rad := orderedAnnulusRadius_meshEdge c e
    have step : orderedAnnulusSiteRadius c u.1≤orderedAnnulusSiteRadius c v.1+1 := by
      rcases hInc with ⟨hs,hd⟩|⟨hd,hs⟩
      · simpa only [hs,hd] using rad.1
      · simpa only [hs,hd] using rad.2
    exact orderedAnnulusInward_noncorner c j e u v hInc (by omega) (by omega)

end TFIMCKG
