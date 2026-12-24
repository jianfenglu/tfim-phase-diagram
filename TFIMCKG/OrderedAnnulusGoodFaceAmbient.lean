module
public import TFIMCKG.OrderedAnnulusAmbientMeasured
public import TFIMCKG.OrderedAnnulusEmbeddedRate
public import TFIMCKG.OrderedFKFaceFiniteExterior

/-! A physical outgoing face rectangle supplies a measurable
good-profile event in one ambient graph. Its failure probability is
bounded by the exact corresponding free subrectangle probability. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 800000
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem orderedAnnulusFace_profile_det
    (v : V ↪ W) (e : E ↪ F) (s d : E → V) (S D : F → W)
    (R : W → Prop)
    (hI : ∀ a, v (s a)=S (e a) ∧ v (d a)=D (e a)) (hR : ∀ u, R (v u))
    (a : F → Bool) :
    orderedAnnulusDecodeProfile S D R (orderedAnnulusRegionalProfile S D R a) ∘ e = a ∘ e := by
  rw [orderedAnnulusDecodeProfile_actual]
  funext b
  have h := hI b
  simp only [Function.comp_apply,orderedAnnulusRegionMask]
  have h₁ : R (S (e b)) := h.1 ▸ hR (s b)
  have h₂ : R (D (e b)) := h.2 ▸ hR (d b)
  simp only [h₁,h₂,and_self,decide_true,Bool.and_true]

variable {E' V' : Type*} [Fintype E'] [Fintype V']

theorem orderedAnnulusFace_bad_embed {M : ℕ}
    (v : GraphFKVertex V' M ↪ W) (e : GraphFKEdge V' E' M ↪ F)
    (s d : E' → V') (S D : F → W) (J : E' → ℝ) (g : ℝ) (K : F → ℝ)
    (hK : ∀ a, 0 ≤ K a) (hJ : ∀ a, graphFKCoupling (V:=V') M J g a = K (e a))
    (hI : ∀ a, v (graphFKSrc s a)=S (e a) ∧ v (graphFKDst d a)=D (e a))
    (A B : V' → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal S D K)
      (fun a => ¬ orderedMeshFaceArmAsCross s d A B (a ∘ e)) ≤
    orderedFKWeightedEvent (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g))
      (fun a => ¬ orderedMeshFaceArmAsCross s d A B a) := by
  let P := orderedMeshFaceArmAsCross (M:=M) s d A B
  have h := orderedFKWeightedEvent_embed_closed v e (graphFKSrc s) (graphFKDst d) S D
    (graphFKCoupling M J g) K hK (fun a => Or.inl (hI a)) hJ P
    (fun _ _ hab => orderedMeshFaceArmAsCross_mono s d A B hab)
  have hPos := fkFreePartition_pos S D K hK
  have hPos' := fkFreePartition_pos (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (fun a => hJ a ▸ hK (e a))
  change orderedFKWeightedEvent (fkFreeBondMarginal S D K) (fun a => ¬P (a ∘ e)) ≤
    orderedFKWeightedEvent (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)) (fun a => ¬P a)
  rw [orderedFKWeightedEvent_complement _ hPos.ne',orderedFKWeightedEvent_complement _ hPos'.ne']
  exact sub_le_sub_left h _

end TFIMCKG
