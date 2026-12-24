module

public import TFIMCKG.OrderedBernoulliCoupling
public import TFIMCKG.OrderedGraphTrotter
public import TFIMCKG.FiniteFKEdgeEnergy

/-! Uniform FK mesh moments. The bare product law can produce a growing
number of clusters, but each additional component consumes a closed
temporal link. Square moments of the true weight stay bounded. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section Graph
variable {V E : Type*} [Fintype V] [Fintype E]

def graphMeshClusters (M : ℕ) (src dst : E → V) (a : GraphFKEdge V E M → Bool) : ℕ :=
  Fintype.card (Quotient (fkClusterSetoid (graphFKSrc src) (graphFKDst dst) a))

def graphMeshDeathCount (M : ℕ) (a : GraphFKEdge V E M → Bool) : ℕ :=
  (Finset.univ.filter fun z : GraphFKVertex V M => a (.inr z) = false).card

private def openTheseEdges {T : Type*} (a : T → Bool) (S : Finset T) : T → Bool :=
  fun e => if e ∈ S then true else a e

private theorem fkClusters_le_openThese {T W : Type*} [Fintype T] [Fintype W]
    (s d : T → W) (a : T → Bool) (S : Finset T) :
    Fintype.card (Quotient (fkClusterSetoid s d a)) ≤
      Fintype.card (Quotient (fkClusterSetoid s d (openTheseEdges a S))) + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show openTheseEdges a ∅ = a by funext i; simp [openTheseEdges]]
    simp
  | @insert e S he ih =>
    have heq : openTheseEdges a (insert e S) = Function.update (openTheseEdges a S) e true := by
      funext i
      by_cases hi : i=e
      · subst i
        simp [openTheseEdges]
      · simp [openTheseEdges,hi,Function.update_of_ne]
    rw [heq,Finset.card_insert_of_notMem he]
    have hs := fkClusterCount_open_ge (src := s) (dst := d) (openTheseEdges a S) e
    omega

omit [Fintype E] in
private theorem graphMeshClusters_le_columns_of_temporal_open (M : ℕ) (src dst : E → V)
    (a : GraphFKEdge V E M → Bool) (ha : ∀ z, a (.inr z) = true) :
    graphMeshClusters M src dst a ≤ Fintype.card V := by
  let S := fkClusterSetoid (graphFKSrc src) (graphFKDst dst) a
  let b : V → Quotient S := fun x => Quotient.mk _ (x,0)
  have hb : Function.Surjective b := by
    intro z
    refine Quotient.inductionOn z ?_
    rintro ⟨x,j⟩
    refine ⟨x,Quotient.sound ?_⟩
    have h (k : ℕ) (hk : k ≤ M) :
        fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) a (x,0) (x,⟨k,by omega⟩) := by
      induction k with
      | zero => exact Relation.EqvGen.refl _
      | succ k ih =>
        have hstep : fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) a
            (x,⟨k,by omega⟩) (x,⟨k+1,by omega⟩) := by
          apply Relation.EqvGen.rel
          refine ⟨.inr (x,⟨k,by omega⟩),ha _,rfl,?_⟩
          change (x,(⟨k,_⟩ : Fin (M+1)) + 1) = _
          congr 1
          apply Fin.ext
          simp only [Fin.val_add,Fin.val_one']
          have hM : 1 < M+1 := by omega
          rw [Nat.mod_eq_of_lt hM,Nat.mod_eq_of_lt (by omega)]
        exact Relation.EqvGen.trans _ _ _ (ih (by omega)) hstep
    exact h j.val (by omega)
  exact Fintype.card_le_of_surjective b hb

/-- Temporal cuts can add at most one cluster each. This holds for the
real multigraph and includes the periodic seam. -/
theorem graphMeshClusters_le_columns_add_deaths (M : ℕ) (src dst : E → V)
    (a : GraphFKEdge V E M → Bool) :
    graphMeshClusters M src dst a ≤ Fintype.card V + graphMeshDeathCount M a := by
  let R := (Finset.univ.filter fun z : GraphFKVertex V M => a (.inr z) = false)
  let e : GraphFKVertex V M ↪ GraphFKEdge V E M := ⟨Sum.inr,Sum.inr_injective⟩
  let T := R.map e
  have ht : ∀ z, (openTheseEdges a T) (.inr z) = true := by
    intro z
    cases h : a (.inr z)
    · have hz : (Sum.inr z : GraphFKEdge V E M) ∈ T := Finset.mem_map.mpr
        ⟨z,by simp [R,h],rfl⟩
      simp [openTheseEdges,hz]
    · simp [openTheseEdges,h]
  have hCard : T.card = graphMeshDeathCount M a := Finset.card_map _
  have h := fkClusters_le_openThese (graphFKSrc src) (graphFKDst dst) a T
  have hp := graphMeshClusters_le_columns_of_temporal_open M src dst (openTheseEdges a T) ht
  exact h.trans (by rw [hCard]; exact Nat.add_le_add_right hp _)

end Graph

section Prod
variable {T : Type*} [Fintype T]

private theorem bernoulliBitMass_nonneg' {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    0 ≤ bernoulliBitMass p b := by
  cases b
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem bernoulliProductMass_nonneg (p : T → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (a : T → Bool) :
    0 ≤ bernoulliProductMass p a :=
  Finset.prod_nonneg (fun e _ => bernoulliBitMass_nonneg' (hp e) (a e))

/-- Exact product moment of the count of closed designated bonds. -/
theorem bernoulliProduct_closed_moment (p : T → ℝ) (F : Finset T) (r : ℝ) :
    (∑ a : T → Bool, bernoulliProductMass p a * r^((F.filter fun e => a e = false).card)) =
      ∏ e ∈ F, (p e+(1-p e)*r) := by
  classical
  let f (e : T) (b : Bool) := bernoulliBitMass (p e) b * (if e ∈ F ∧ b = false then r else 1)
  have he (a : T → Bool) :
      bernoulliProductMass p a * r^((F.filter fun e => a e = false).card) = ∏ e, f e (a e) := by
    unfold f bernoulliProductMass
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_const]
    have hf : F.filter (fun e => a e = false) =
        Finset.univ.filter (fun e => e ∈ F ∧ a e = false) := by ext e; simp
    rw [hf,Finset.prod_filter]
  simp_rw [he]
  rw [show (∑ a : T → Bool, ∏ e, f e (a e)) = ∏ e, ∑ o : Bool,f e o by
    simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)]
  have hf : (∏ e ∈ F, (p e+(1-p e)*r)) =
      ∏ e : T, if e ∈ F then (p e+(1-p e)*r) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext e
    simp
  rw [hf]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : e ∈ F
  · simp [f,h,bernoulliBitMass]
  · simp [f,h,bernoulliBitMass]

theorem bernoulliProduct_totalMass (p : T → ℝ) : ∑ a : T → Bool, bernoulliProductMass p a = 1 := by
  simpa using bernoulliProduct_closed_moment p ∅ 1

end Prod
section WeightedGraph
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Mesh-uniform true random cluster weight square moment. This removes
the possible mesh-size growth of the cluster weight from the convergence
argument. The bound uses only total expected deaths on the base law. -/
theorem graphMesh_cluster_weight_sq_mean_le (M : ℕ) (src dst : E → V)
    (p : GraphFKEdge V E M → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) :
    (∑ a, bernoulliProductMass p a * ((2:ℝ)^graphMeshClusters M src dst a)^2) ≤
        (4:ℝ)^Fintype.card V * Real.exp
          (3 * ∑ z : GraphFKVertex V M, (1 - p (Sum.inr z))) := by
  let E' : GraphFKVertex V M ↪ GraphFKEdge V E M := ⟨Sum.inr,Sum.inr_injective⟩
  let T := (Finset.univ : Finset (GraphFKVertex V M)).map E'
  have hd (a : GraphFKEdge V E M → Bool) :
      (T.filter fun e => a e = false).card = graphMeshDeathCount M a := by
    unfold graphMeshDeathCount
    dsimp only [T]
    rw [Finset.filter_map,Finset.card_map]
    rfl
  calc
    _ ≤ ∑ a, bernoulliProductMass p a * ((4:ℝ)^Fintype.card V * (4:ℝ)^graphMeshDeathCount M a) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (bernoulliProductMass_nonneg p hp a)
      rw [← pow_add, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
      have h := graphMeshClusters_le_columns_add_deaths M src dst a
      exact pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (by omega)
    _ = (4:ℝ)^Fintype.card V * ∏ z : GraphFKVertex V M, (p (Sum.inr z)+(1-p (Sum.inr z))*4) := by
      simp_rw [mul_left_comm (bernoulliProductMass p _), ← Finset.mul_sum, ← hd]
      congr 1
      trans ∏ e ∈ T, (p e+(1-p e)*4)
      · convert bernoulliProduct_closed_moment p T 4 using 1
        apply Finset.sum_congr (by ext; simp)
        intro e _
        rfl
      · simp [T,E',Finset.prod_map]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum,Real.exp_sum]
      apply Finset.prod_le_prod₀
      · intro z _
        have h := hp (.inr z)
        nlinarith [h.1,h.2]
      · intro z _
        have h := Real.add_one_le_exp (3*(1-p (.inr z)))
        linarith

end WeightedGraph

end TFIMCKG
