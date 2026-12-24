module
public import TFIMCKG.OrderedWorldlineConstantGhostKernel

/-! Exact sparse physical raw moment for fixed boxes under constant
plus or minus exterior. Repeated positions in the line test are counted
with multiplicity through distinct ghost-edge labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]
variable [MeasurableSpace V] [MeasurableSingletonClass V]

def orderedConstantSparseQuantumMoment (s d : E→V) (h : H→V) (K g u : ℝ)
    (k : ℕ) (pos : Fin k→V) (x : V) (b : Bool) : ℝ :=
  orderedSparseQuantumRawMoment s d (Sum.elim h pos) (fun _=>K)
    (Sum.elim (fun _=>K*spin b) (fun _=>0))
    (Sum.elim (fun _=>0) (fun _=>u)) g x false

private theorem orderedMeshSiteField_zero (M : ℕ) (k : ℕ) (pos : Fin k→V) :
    orderedMeshSiteField M pos (fun _=>0)=0 := by
  funext z
  unfold orderedMeshSiteField
  simp

theorem orderedConstantSparseMeshMoment_eq (M : ℕ) (s d : E→V) (h : H→V)
    (K g u : ℝ) (k : ℕ) (pos : Fin k→V) (x : V) (b : Bool) :
    orderedSparseRawMeshMoment M s d (Sum.elim h pos) (fun _=>K)
      (Sum.elim (fun _=>K*spin b) (fun _=>0))
      (Sum.elim (fun _=>0) (fun _=>u)) g x false =
    orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M (fun _=>K) g (fun _=>K*spin b)) (.inr ())
      (fun σ=>orderedWorldlineMeshSparseTilt M k pos u (σ ∘ Sum.inl)) := by
  let h' := Sum.elim h pos
  let D : H ⊕ Fin k→ℝ := Sum.elim (fun _=>0) (fun _=>u)
  let src := ghostTrotterSrc (n:=M) s h'
  let dst := ghostTrotterDst (H:=H ⊕ Fin k) (n:=M) d
  let shift : GhostTrotterEdge V E (H ⊕ Fin k) M→ℝ :=
    Sum.elim (fun _=>0) (fun p=>D p.1/((M:ℝ)+1))
  have ht (σ : GhostTrotterVertex V M→Bool) (hσ : σ (.inr ())=true) :
      orderedSpinFieldTilt src dst shift σ =
        orderedWorldlineMeshSparseTilt M k pos u (σ ∘ Sum.inl) := by
    unfold orderedSpinFieldTilt orderedWorldlineMeshSparseTilt
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [src,dst,h',shift,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,
      ghostTrotterSrc,ghostTrotterDst,hσ,show spin true=1 by rfl,mul_one]
    let f : ((H×Fin (M+1)) ⊕ (Fin k×Fin (M+1)))→ℝ := Sum.elim
      (fun _=>0) (fun p=>u/((M:ℝ)+1)*spin (σ (.inl (pos p.1,p.2))))
    change (∑ q : (H ⊕ Fin k)×Fin (M+1), D q.1/((M:ℝ)+1)*spin (σ (.inl (h' q.1,q.2)))) = _
    rw [Fintype.sum_equiv (Equiv.sumProdDistrib H (Fin k) (Fin (M+1))) _ f
      (by rintro ⟨j|j,i⟩ <;> simp [f,D,h'])]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [f,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,zero_add,Function.comp_apply]
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    <;> push_cast
  unfold orderedSparseRawMeshMoment
  dsimp only
  simp only [Bool.false_eq_true,ite_false,one_mul]
  change orderedGhostPinnedSpinAverage src dst _ (.inr ()) (orderedSpinFieldTilt src dst shift) = _
  have hObs : orderedGhostPinnedSpinAverage src dst
      (ghostTrotterStrength M (fun _=>K) g (Sum.elim (fun _=>K*spin b) (fun _=>0)))
      (.inr ()) (orderedSpinFieldTilt src dst shift) =
    orderedGhostPinnedSpinAverage src dst
      (ghostTrotterStrength M (fun _=>K) g (Sum.elim (fun _=>K*spin b) (fun _=>0)))
      (.inr ()) (fun σ=>orderedWorldlineMeshSparseTilt M k pos u (σ ∘ Sum.inl)) := by
    unfold orderedGhostPinnedSpinAverage
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs with hσ
    · rw [ht σ hσ]
    · rfl
  rw [hObs]
  unfold src dst h'
  rw [orderedGhostPinnedAverage_as_Ising,orderedGhostPinnedAverage_as_Ising,orderedMeshSiteField_sum,
    orderedMeshSiteField_zero,add_zero]

/-- Exact fixed-box plus/minus sparse exponential values used in the
one-sided physical DLR envelopes. -/
theorem orderedPoisson_constKernel_sparseMoment
    (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1) (g : ℝ≥0)
    (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ))
    (s d : E→V) (h : H→V) (K u : ℝ) (k : ℕ) (pos : Fin k→V) (x : V) (b : Bool) :
    orderedWorldlineTiltMean (orderedPoissonWorldlineBridge r p)
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (fun _ _=>b))
      (orderedPoissonPhysicalSparseTilt k pos u) =
    orderedConstantSparseQuantumMoment s d h K g u k pos x b := by
  apply orderedPoisson_constKernel_eq_meshLimit r p hp g hr hg s d h K b
    (fun M=>orderedWorldlineMeshSparseTilt M k pos u) _
    (orderedPoissonPhysicalSparseRiemann _ k pos u)
  unfold orderedConstantSparseQuantumMoment
  apply (orderedSparseRawMeshMoment_tendsto s d (Sum.elim h pos) (fun _=>K)
    (Sum.elim (fun _=>K*spin b) (fun _=>0)) (Sum.elim (fun _=>0) (fun _=>u)) (g:ℝ) hg x false).congr
  intro M
  exact orderedConstantSparseMeshMoment_eq M s d h K g u k pos x b

end TFIMCKG
