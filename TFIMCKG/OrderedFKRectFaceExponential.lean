module
public import TFIMCKG.OrderedFKFaceExponentialAssembly
public import TFIMCKG.OrderedFKPhysicalWindow
public import TFIMCKG.OrderedFKRectFaceIncidence

/-! Exponential continuum exposed-face consequence for the
homogeneous open rectangle. The sole probabilistic premise is the
literal upper-row no-contact estimate. Constants are determined by
the source exponential rate and the finite vertical corridor depth. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

theorem orderedFKRectFace_exponential_from_upper
    (d : ℕ) (hPos : 0 < d) (K g c₀ C₀ : ℝ)
    (hK : 0 < K) (hg : 0 < g) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∃ c A : ℝ, 0 < c ∧ ∀ (n h : ℕ) (hd : d ≤ h)
      (μ : MeasurableSpace (OrderedRectBond n h ⊕ OrderedRectSite n h))
      (_ : @MeasurableSingletonClass (OrderedRectBond n h ⊕ OrderedRectSite n h) μ)
      (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
      (_ : Disjoint (U.map (orderedRectFaceEmbed hd)) T),
      let s := @orderedRectBondSrc n h
      let t := @orderedRectBondDst n h
      A ≤ (U.card:ℝ) →
      orderedPlainContinuumNoCross s t (fun _ => K) g (orderedRectFaceOldMask n h d)
        (· ∈ U.map (orderedRectFaceEmbed hd)) (· ∈ T) (fun _ => hK.le) hg.le ≤
        C₀*Real.exp (-c₀*(U.card:ℝ)) →
      orderedCircleFaceArmFailure s t (fun _ => K) (fun _ => hK.le) g hg.le
        (· ∈ orderedRectBottomSources U) (· ∈ T) ≤
        (C₀+2)*Real.exp (-c*(U.card:ℝ)) := by
  obtain ⟨η,c,A,hη,hη₁,hc,hCal⟩ := orderedFKFaceCalibration_all (4*K) g K c₀ C₀ d
    (by positivity) hg hK hc₀ hC₀
  refine ⟨c,A,hc,?_⟩
  intro n h hd μ hμ U T hDisj
  dsimp only
  intro hLarge hUp
  let := μ
  let := hμ
  obtain ⟨m,r,j,hmr,hj,hBnd⟩ := hCal U.card hLarge
  have hF := orderedFKRectFace_noArm_continuum hd hPos U T m r j hmr hj
    (fun _ => K) g K (4*K) η hg hK.le (fun _ => le_rfl)
    (by intro x; exact orderedRectFaceIncident_budget (fun _ => K) K hK.le (fun _ => le_rfl) x) hDisj
    (orderedMeshPhysicalWindow η) (orderedMeshPhysicalWindow_admissible η hη.le hη₁)
    (orderedMeshPhysicalWindow_limit η hη.le)
  exact hF.trans (hBnd _ hUp)

end TFIMCKG
