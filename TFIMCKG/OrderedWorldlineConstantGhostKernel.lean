module
public import TFIMCKG.OrderedPoissonWorldlineDLRTests
public import TFIMCKG.OrderedSignedWorldlineReference
public import TFIMCKG.OrderedMeshIsingFields
public import TFIMCKG.OrderedSparseRawMomentLimit

/-! A permanent plus ghost with signed collar couplings reproduces the
constant-sign mesh conditional laws. A negative boundary changes the
real field, not the probabilistic sign of the finite partition. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]

private theorem orderedKernel_sum_pin_unit {A : Type} [Fintype A] (F : (A⊕Unit→Bool)→ℝ) :
    (∑ σ : A⊕Unit→Bool,if σ (.inr ()) then F σ else 0) =
      ∑ s : A→Bool,F (Sum.elim s (fun _=>true)) := by
  let e := Equiv.sumArrowEquivProdArrow A Unit Bool
  let G (s : (A→Bool)×(Unit→Bool)) : ℝ :=
    if s.2 () then F (Sum.elim s.1 s.2) else 0
  calc
    _ = ∑ r,G r := Fintype.sum_equiv e _ _ (fun σ=>by
      have he : Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)=σ := by
        funext z
        cases z <;> rfl
      change (if σ (.inr ()) then F σ else 0)=
        (if σ (.inr ()) then F (Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)) else 0)
      rw [he])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single (fun _ : Unit=>true)]
      · simp only [G,ite_true]
      · intro b _ hb
        have h : b ()=false := by
          cases he : b () with
          | false => rfl
          | true =>
            exfalso
            apply hb
            funext u
            cases u
            exact he
        simp only [G,h,Bool.false_eq_true,ite_false]
      · simp

private theorem orderedKernel_meshField_energy [DecidableEq V] (M : ℕ) (h : H→V)
    (B : H→ℝ) (σ : SpinConfig (GraphFKVertex V M)) :
    (∑ z,orderedMeshSiteField M h B z * spin (σ z)) =
      ∑ p : H×Fin (M+1), B p.1/((M:ℝ)+1)*spin (σ (h p.1,p.2)) := by
  unfold orderedMeshSiteField
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem orderedKernel_ghostWeight_eq_Ising [DecidableEq V] (M : ℕ) (s d : E→V)
    (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ) (σ : SpinConfig (GraphFKVertex V M)) :
    fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) (Sum.elim σ (fun _=>true)) =
      disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (orderedMeshSiteField M h B) σ := by
  unfold disorderedIsingWeight fkSpinWeight
  rw [Fintype.prod_sum_type]
  simp only [ghostTrotterSrc,ghostTrotterDst,ghostTrotterStrength,Sum.elim_inl,Sum.elim_inr]
  rw [orderedKernel_meshField_energy,Real.exp_sum]
  have hspin : spin true=1 := rfl
  simp only [hspin,mul_one]

/-- Remove the plus ghost for an arbitrary real function on the
interior spin word, not just the center spin. -/
theorem orderedGhostPinnedAverage_as_Ising (M : ℕ) (s d : E→V) (h : H→V)
    (J : E→ℝ) (B : H→ℝ) (g : ℝ) (F : SpinConfig (GraphFKVertex V M)→ℝ) :
    orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) (.inr ()) (fun σ=>F (σ ∘ Sum.inl)) =
    disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshSiteField M h B) F := by
  let W := disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (orderedMeshSiteField M h B)
  let G := fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
  let N (σ : GhostTrotterVertex V M→Bool) := F (σ ∘ Sum.inl)*G σ
  unfold orderedGhostPinnedSpinAverage
  have hRatio := congrArg₂ (·/·) (orderedKernel_sum_pin_unit N) (orderedKernel_sum_pin_unit G)
  have hUniv {S : Type} (e₁ e₂ : Fintype S) (f : S→ℝ) :
      (∑ z ∈ @Finset.univ S e₁,f z)=(∑ z ∈ @Finset.univ S e₂,f z) := by
    rw [Subsingleton.elim e₁ e₂]
  refine Eq.trans ?_ (Eq.trans hRatio ?_)
  · apply congrArg₂ (·/·)
    · exact hUniv _ _ (fun σ : GhostTrotterVertex V M→Bool=>if σ (.inr ()) then N σ else 0)
    · exact hUniv _ _ (fun σ : GhostTrotterVertex V M→Bool=>if σ (.inr ()) then G σ else 0)
  have hN (σ : SpinConfig (GraphFKVertex V M)) : N (Sum.elim σ (fun _=>true)) = F σ*W σ :=
    congrArg (F σ*·) (orderedKernel_ghostWeight_eq_Ising M s d h J B g σ)
  have hD (σ : SpinConfig (GraphFKVertex V M)) : G (Sum.elim σ (fun _=>true)) = W σ :=
    orderedKernel_ghostWeight_eq_Ising M s d h J B g σ
  simp_rw [hN,hD]
  have hStd : (∑ σ,F σ*W σ)/(∑ σ,W σ)=disorderedLawMean (disorderedSpinNormalized W) F := by
    unfold disorderedLawMean disorderedSpinNormalized
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  refine Eq.trans ?_ hStd
  apply congrArg₂ (·/·)
  · exact hUniv _ _ (fun σ : SpinConfig (GraphFKVertex V M)=>F σ*W σ)
  · exact hUniv _ _ W

theorem orderedWorldlineConstField_eq_ghost (M : ℕ) (h : H→V) (K : ℝ) (b : Bool) :
    orderedSignedWorldlineMeshField M K h (fun _ _=>b) =
      orderedMeshSiteField M h (fun _=>K*spin b) := by
  funext z
  unfold orderedSignedWorldlineMeshField orderedMeshSiteField
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : h a=z.1
  · rw [Finset.sum_eq_single z.2]
    · simp [ha,Prod.ext_iff]
      ring
    · intro j _ hj
      simp [Prod.ext_iff,ha,hj]
    · simp
  · simp [Prod.ext_iff,ha]

theorem orderedWorldlineConstMeshMean_eq_ghost (M : ℕ) (s d : E→V) (h : H→V)
    (K g : ℝ) (b : Bool) (F : SpinConfig (GraphFKVertex V M)→ℝ) :
    orderedSignedWorldlineMeshMean M s d h K g (fun _ _=>b) F =
      orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength M (fun _=>K) g (fun _=>K*spin b)) (.inr ())
        (fun σ=>F (σ ∘ Sum.inl)) := by
  unfold orderedSignedWorldlineMeshMean
  rw [orderedWorldlineConstField_eq_ghost]
  exact (orderedGhostPinnedAverage_as_Ising M s d h _ _ g F).symm

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Numerical limit uniqueness transports an exact fixed-mesh
constant-boundary identity to the common continuum conditioned kernel. -/
theorem orderedPoisson_constKernel_eq_meshLimit
    (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1) (g : ℝ≥0) (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ))
    (s d : E→V) (h : H→V) (K : ℝ) (b : Bool)
    (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : OrderedPoissonWorldlineSample V→ℝ)
    (T : OrderedWorldlineRawTestRiemann (orderedPoissonWorldlineBridge r p) orderedPoissonWorldlinePath FM F)
    (c : ℝ)
    (hMesh : Tendsto (fun M=>orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength M (fun _=>K) (g:ℝ) (fun _=>K*spin b)) (.inr ())
        (fun σ=>FM M (σ ∘ Sum.inl))) atTop (𝓝 c)) :
    orderedWorldlineTiltMean (orderedPoissonWorldlineBridge r p)
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (fun _ _=>b)) F = c := by
  let ν := orderedPoissonWorldlineBridge r p
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability r p hp g hr
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d r p hp g hr hg
  let R := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K (fun _ _=>b)
    (fun _=>orderedFiniteJump_const (spin b)))
  have hw := orderedWorldlineRawSignedRiemann_tiltLimit ν orderedPoissonWorldlinePath s d h K _ FM F R T
  have reg := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d h K (g:ℝ)
    (fun _ _=>b) U
  apply tendsto_nhds_unique hw
  apply hMesh.congr
  intro M
  rw [← reg M (FM M)]
  exact (orderedWorldlineConstMeshMean_eq_ghost M s d h K (g:ℝ) b (FM M)).symm

end TFIMCKG
