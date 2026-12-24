module
public import TFIMCKG.OrderedFKDyadicFreeCylinderLimit

/-! Stochastic comparison of actual finite continuum free FK laws on
finite lists of open/vacancy cells. Arbitrary increasing finite tests,
not only all-true cylinders, are needed for local path-event comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V W E G I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype G] [Fintype I]
variable [MeasurableSpace (E⊕V)] [MeasurableSpace (G⊕W)]
  [MeasurableSingletonClass (E⊕V)] [MeasurableSingletonClass (G⊕W)] [Nonempty V] [Nonempty W]

def orderedFKDyadicTestMesh {M : ℕ} (q : I→OrderedFKDyadicIndex (E⊕V))
    (F : (I→Bool)→ℝ) (a : GraphFKEdge V E M→Bool) : ℝ :=
  F (fun i=>orderedFKMeshDyadicCode M a (q i))

def orderedFKDyadicTestCircle (q : I→OrderedFKDyadicIndex (E⊕V))
    (F : (I→Bool)→ℝ) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
  F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i))

theorem orderedFKDyadicTestPhysical_tendsto (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (E⊕V)) (F : (I→Bool)→ℝ)
    (hF : ∀ w, |F w|≤1) :
    Tendsto (fun M : ℕ=>fkFreeAverage (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling M J g) (orderedFKDyadicTestMesh q F)) atTop
      (𝓝 (∫w,orderedFKDyadicTestCircle q F w ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)) := by
  let S := Finset.univ.image q
  let qi (i : I) : S := ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let F' (w : S→Bool) : ℝ := F (w∘qi)
  exact orderedFKDyadicPhysical_cylinder_tendsto s d J hJ g hg S F' (fun w=>hF (w∘qi))

private theorem orderedFKDyadicTestAverage_one_sub {T L : Type*} [Fintype T] [Fintype L]
    (s d : L→T) (J : L→ℝ) (hJ : ∀ e,0≤J e) (A : (L→Bool)→ℝ) :
    fkFreeAverage s d J (fun a=>1-A a)=1-fkFreeAverage s d J A := by
  unfold fkFreeAverage
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sub_div]
  congr 1
  exact div_self (fkFreePartition_pos s d J hJ).ne'

theorem orderedFKDyadicTestMesh_embedding (M : ℕ)
    (ev : V↪W) (ee : E↪G) (s d : E→V) (S D : G→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (J : E→ℝ) (K : G→ℝ) (hJ : ∀ e,J e=K (ee e)) (hK : ∀ e,0≤K e)
    (g : ℝ) (hg : 0<g) (q : I→OrderedFKDyadicIndex (E⊕V))
    (F : (I→Bool)→ℝ) (hF : ∀ w,0≤F w) (hFm : Monotone F) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedFKDyadicTestMesh q F)≤
    fkFreeAverage (graphFKSrc S) (graphFKDst D) (graphFKCoupling M K g)
      (orderedFKDyadicTestMesh (orderedFKDyadicReindex ev ee∘q) F) := by
  let et := Function.Embedding.refl (Fin (M+1))
  let ep : GraphFKVertex V M↪GraphFKVertex W M := ev.prodMap et
  let ef : GraphFKEdge V E M↪GraphFKEdge W G M := (ee.prodMap et).sumMap ep
  have hc (e : GraphFKEdge V E M) :
      (ep (graphFKSrc s e)=graphFKSrc S (ef e) ∧ ep (graphFKDst d e)=graphFKDst D (ef e)) ∨
      (ep (graphFKSrc s e)=graphFKDst D (ef e) ∧ ep (graphFKDst d e)=graphFKSrc S (ef e)) := by
    rcases e with ⟨e,t⟩|⟨e,t⟩
    · rcases hi e with hh|hh
      · exact .inl ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
      · exact .inr ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
    · exact .inl ⟨rfl,rfl⟩
  have hcouple (e : GraphFKEdge V E M) : graphFKCoupling M J g e=graphFKCoupling M K g (ef e) := by
    rcases e with ⟨e,t⟩|⟨e,t⟩
    · change J e / _=K (ee e) / _
      rw [hJ]
    · rfl
  let A := fun a : GraphFKEdge V E M→Bool=>1-orderedFKDyadicTestMesh q F a
  have hAnti : Antitone A := by
    intro a b hab
    apply sub_le_sub_left
    apply hFm
    intro i
    change orderedFKMeshDyadicCode M a (q i) ≤ orderedFKMeshDyadicCode M b (q i)
    cases h : orderedFKMeshDyadicCode M a (q i)
    · simp
    · rw [orderedFKMeshDyadicCode_true_mono hab (q i) h]
  have hOne (a : GraphFKEdge V E M→Bool) : A a≤1 := by
    exact sub_le_self 1 (hF _)
  have h := orderedFKAverage_injective_decreasing ep ef (graphFKSrc s) (graphFKDst d)
    (graphFKSrc S) (graphFKDst D) (graphFKCoupling M J g) (graphFKCoupling M K g) hc hcouple
    (graphFKCoupling_nonneg M K g hg hK) A hAnti hOne
  have hA (a : GraphFKEdge W G M→Bool) : A (a∘ef)=
      1-orderedFKDyadicTestMesh (orderedFKDyadicReindex ev ee∘q) F a := by
    unfold A orderedFKDyadicTestMesh
    simp only [ef,ep,et,orderedFKMeshDyadicCode_reindex,Function.comp_apply]
  simp_rw [hA] at h
  rw [orderedFKDyadicTestAverage_one_sub _ _ _ (graphFKCoupling_nonneg M K g hg hK),
    orderedFKDyadicTestAverage_one_sub _ _ _ (graphFKCoupling_nonneg M J g hg (fun e => (hJ e).symm ▸ hK (ee e)))] at h
  linarith only [h]

theorem orderedFKDyadicTestPhysical_embedding
    (ev : V↪W) (ee : E↪G) (s d : E→V) (S D : G→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (J : E→ℝ) (K : G→ℝ) (hJ : ∀ e,J e=K (ee e)) (hK : ∀ e,0≤K e)
    (g : ℝ) (hg : 0<g) (q : I→OrderedFKDyadicIndex (E⊕V))
    (F : (I→Bool)→ℝ) (hF : ∀ w,F w∈Set.Icc (0:ℝ) 1) (hFm : Monotone F) :
    (∫w,orderedFKDyadicTestCircle q F w
      ∂orderedPhysicalFKFreeMarkLaw s d J (fun e=>(hJ e).symm ▸ hK (ee e)) g hg)≤
    ∫w,orderedFKDyadicTestCircle (orderedFKDyadicReindex ev ee∘q) F w
      ∂orderedPhysicalFKFreeMarkLaw S D K hK g hg := by
  have hF' (w : I→Bool) : |F w|≤1 := by rw [abs_of_nonneg (hF w).1]; exact (hF w).2
  apply le_of_tendsto_of_tendsto'
    (orderedFKDyadicTestPhysical_tendsto s d J (fun e=>(hJ e).symm ▸ hK (ee e)) g hg q F hF')
    (orderedFKDyadicTestPhysical_tendsto S D K hK g hg (orderedFKDyadicReindex ev ee∘q) F hF')
  intro M
  exact orderedFKDyadicTestMesh_embedding M ev ee s d S D hi J K hJ hK g hg q F
    (fun w=>(hF w).1) hFm

end TFIMCKG
