module
public import TFIMCKG.OrderedFKTemporalDefects
public import TFIMCKG.OrderedFKExposedFaceTrial

/-! Product cost for short time-component witnesses on distinct
physical columns; a binomial union bound then controls how many
columns have a short gap. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem orderedMeshTemporalDefect_support {M : ℕ} (x : V)
    (P : Finset (Fin (M+1) × Fin (M+1))) :
    orderedFKEventSupport (orderedMeshTimeCells M E x) (orderedMeshTemporalDefect x P) := by
  intro e he w b
  have hne (t : Fin (M+1)) : (.inr (x,t) : GraphFKEdge V E M) ≠ e := by
    intro h
    apply he
    exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,h⟩
  have hup (t : Fin (M+1)) :
      @Function.update _ _ (fun a b => Classical.propDecidable (a = b)) w e b (.inr (x,t)) = w (.inr (x,t)) :=
    @Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ (hne t) b w
  unfold orderedMeshTemporalDefect
  constructor <;> rintro ⟨z,hz,h1,h2⟩ <;> refine ⟨z,hz,?_,?_⟩
  · simpa only [hup z.1] using h1
  · simpa only [hup z.2] using h2
  · simpa only [hup z.1] using h1
  · simpa only [hup z.2] using h2

/-- A specified set of N physical columns all having a short
gap pays (q^N), even after arbitrary exposure away from them. -/
theorem orderedFKMeshShortPairs_all_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (I : Finset V)
    (k : ℕ) (hk : k ≤ M)
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ x ∈ I, ∀ t, orderedFKDoesNotRead A (.inr (x,t))) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ ∀ x ∈ I,
          orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w) ≤
      (4*g^2*((k:ℝ)/((M:ℝ)+1)))^I.card *
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let q := 4*g^2*((k:ℝ)/((M:ℝ)+1))
  let B (x : V) (w : GraphFKEdge V E M → Bool) : Prop := ¬orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hCond (x : V) : orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) H
      (orderedMeshTimeCells M E x) (B x) (1-q) := by
    intro T hT
    have h := orderedFKMeshShortPairs_le s d J g hJ hg x k hk T
      (fun t => hT _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩))
    have hSplit := orderedFKEventMass_split (graphFKSrc s) (graphFKDst d) H T
      (orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk))
    change _ ≤ orderedFKEventMass _ _ H (fun w => T w ∧ ¬orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w)
    linarith only [h,hSplit]
  have h := orderedFKDisjointTrials_none_le (graphFKSrc s) (graphFKDst d) H A I
    (orderedMeshTimeCells M E) B (fun _ => 1-q)
    (fun x hx e he => by
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp he
      exact hRead x hx t)
    (fun x _ y _ hxy => orderedMeshCorridorSupport_disjoint M
      (fun _ : E => ∅) (u := .inl x) (v := .inl y) (fun h => hxy (Sum.inl.inj h)))
    (fun x _ e he => orderedFKDoesNotRead_not e (orderedMeshTemporalDefect_support x _ e he))
    (fun _ _ => by linarith only [hq])
    (fun x _ => hCond x)
  have heq : (fun w => A w ∧ ∀ x ∈ I, ¬B x w) =
      (fun w => A w ∧ ∀ x ∈ I, orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w) := by
    funext w
    apply propext
    simp [B]
  rw [heq,show 1-(1-q) = q by ring,Finset.prod_const] at h
  exact h

/-- The usual binomial union bound for the number of short-gap columns
under the original coupled FK law, with no product-law replacement. -/
theorem orderedFKMeshShortPairs_count_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (I : Finset V)
    (k : ℕ) (hk : k ≤ M) (n : ℕ)
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ x ∈ I, ∀ t, orderedFKDoesNotRead A (.inr (x,t))) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ n ≤ (I.filter fun x =>
          orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w).card) ≤
      ((I.card.choose n:ℝ)*(4*g^2*((k:ℝ)/((M:ℝ)+1)))^n) *
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  classical
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let q := 4*g^2*((k:ℝ)/((M:ℝ)+1))
  let B (x : V) (w : GraphFKEdge V E M → Bool) : Prop := orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) H
  have hH := graphFKCoupling_nonneg M J g hg hJ (V := V)
  calc
    _ ≤ mass (fun w => A w ∧ ∃ S ∈ I.powersetCard n, ∀ x ∈ S, B x w) := by
      apply orderedFKEventMass_mono _ _ _ hH
      rintro w ⟨hA,hn⟩
      obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq hn
      exact ⟨hA,S,Finset.mem_powersetCard.mpr
        ⟨hS.trans (Finset.filter_subset _ _),hCard⟩,
        fun x hx => (Finset.mem_filter.mp (hS hx)).2⟩
    _ ≤ ∑ S ∈ I.powersetCard n, mass (fun w => A w ∧ ∀ x ∈ S, B x w) :=
      orderedFKEventMass_exists_le_sum _ _ _ hH _ A (fun S w => ∀ x ∈ S, B x w)
    _ ≤ ∑ _S ∈ I.powersetCard n, q^n*mass A := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hSub,hCard⟩ := Finset.mem_powersetCard.mp hS
      have h := orderedFKMeshShortPairs_all_le s d J g hJ hg S k hk A (fun x hx => hRead x (hSub hx))
      rw [hCard] at h
      exact h
    _ = _ := by rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,← mul_assoc]

end TFIMCKG
