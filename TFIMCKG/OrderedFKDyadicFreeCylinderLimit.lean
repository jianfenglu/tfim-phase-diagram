module
public import TFIMCKG.OrderedFKDyadicFreeEmbedding

/-! Exact continuum positive cylinder comparison for fixed volumes.
The nested-domain statement uses the original finite physical law;
it does not assume or state a thermodynamic construction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V W E G I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype G] [Fintype I]
variable [MeasurableSpace (E⊕V)] [MeasurableSpace (G⊕W)]
  [MeasurableSingletonClass (E⊕V)] [MeasurableSingletonClass (G⊕W)] [Nonempty V] [Nonempty W]

def orderedFKDyadicPositiveCircle (q : I→OrderedFKDyadicIndex (E⊕V))
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
  if ∀ i,orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i)=true then 1 else 0

theorem orderedFKDyadicPhysical_positive_tendsto (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (E⊕V)) :
    Tendsto (fun M : ℕ=>fkFreeAverage (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling M J g) (orderedFKDyadicPositiveMesh q)) atTop
      (𝓝 (∫w,orderedFKDyadicPositiveCircle q w ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)) := by
  let S := Finset.univ.image q
  let qi (i : I) : S := ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let F (w : S→Bool) : ℝ := if ∀ i,w (qi i)=true then 1 else 0
  have hF (w : S→Bool) : |F w|≤1 := by
    unfold F
    split <;> norm_num
  have h := orderedFKDyadicPhysical_cylinder_tendsto s d J hJ g hg S F hF
  have hMesh (M : ℕ) (w : GraphFKEdge V E M→Bool) :
      F (fun z=>orderedFKMeshDyadicCode M w z.val)=orderedFKDyadicPositiveMesh q w := by
    unfold F orderedFKDyadicPositiveMesh
    dsimp [qi]
  have hC (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
      F (fun z=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w z.val)=
        orderedFKDyadicPositiveCircle q w := by
    unfold F orderedFKDyadicPositiveCircle
    dsimp [qi]
  simp_rw [hMesh,hC] at h
  exact h

theorem orderedFKDyadicPhysical_positive_embedding
    (ev : V↪W) (ee : E↪G) (s d : E→V) (S D : G→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (J : E→ℝ) (K : G→ℝ) (hJ : ∀ e,J e=K (ee e)) (hK : ∀ e,0≤K e)
    (g : ℝ) (hg : 0<g) (q : I→OrderedFKDyadicIndex (E⊕V)) :
    (∫w,orderedFKDyadicPositiveCircle q w
      ∂orderedPhysicalFKFreeMarkLaw s d J (fun e=>(hJ e).symm ▸ hK (ee e)) g hg)≤
    ∫w,orderedFKDyadicPositiveCircle (orderedFKDyadicReindex ev ee∘q) w
      ∂orderedPhysicalFKFreeMarkLaw S D K hK g hg := by
  apply le_of_tendsto_of_tendsto'
    (orderedFKDyadicPhysical_positive_tendsto s d J (fun e=>(hJ e).symm ▸ hK (ee e)) g hg q)
    (orderedFKDyadicPhysical_positive_tendsto S D K hK g hg (orderedFKDyadicReindex ev ee∘q))
  intro M
  exact orderedFKDyadicPositiveMesh_embedding M ev ee s d S D hi J K hJ hK g hg q

end TFIMCKG
