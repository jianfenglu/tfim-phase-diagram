module
public import TFIMCKG.OrderedFKMeshCorridorRates

/-! Uniform finite-mesh bounds on short time components used by the
exposed-face proof. Two nearby deaths are charged as a pair under the
original correlated FK measure, even after exposing other columns. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X : Type*} [Fintype V] [Fintype E]

theorem orderedFKEventMass_exists_le_sum (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (D : Finset X) (A : (E → Bool) → Prop)
    (P : X → (E → Bool) → Prop) :
    orderedFKEventMass s d J (fun w => A w ∧ ∃ i ∈ D, P i w) ≤
      ∑ i ∈ D, orderedFKEventMass s d J (fun w => A w ∧ P i w) := by
  classical
  unfold orderedFKEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  let f (i : X) : ℝ :=
    @ite ℝ (A w ∧ P i w) (Classical.propDecidable _) (fkFreeBondMarginal s d J w) 0
  change _ ≤ ∑ i ∈ D, f i
  have hf (i) : 0 ≤ f i := by
    unfold f
    split
    · exact fkFreeBondMarginal_nonneg s d J hJ w
    · exact le_rfl
  by_cases h : A w ∧ ∃ i ∈ D, P i w
  · rw [ite_eq_left h]
    obtain ⟨hA,i,hi,hP⟩ := h
    have hv : f i = fkFreeBondMarginal s d J w := by simp [f,hA,hP]
    rw [← hv]
    exact Finset.single_le_sum (f := f) (fun i _ => hf i) hi
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun i _ => hf i)

def orderedMeshTemporalDefect {M : ℕ} (x : V)
    (P : Finset (Fin (M+1) × Fin (M+1))) (w : GraphFKEdge V E M → Bool) : Prop :=
  ∃ z ∈ P, w (.inr (x,z.1)) = false ∧ w (.inr (x,z.2)) = false

/-- If a temporal defect is witnessed by any designated pair of
distinct death cells, its conditional mass is bounded by the number
of candidate pairs times the square of the one-cell finite-energy
upper bound. This is uniform under arbitrary conditioning off the
column. -/
theorem orderedFKMeshTemporalDefect_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (x : V)
    (P : Finset (Fin (M+1) × Fin (M+1))) (hP : ∀ z ∈ P, z.1 ≠ z.2)
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ t, orderedFKDoesNotRead A (.inr (x,t))) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ orderedMeshTemporalDefect x P w) ≤
      ((P.card:ℝ) * (1-Real.exp (-2*g/((M:ℝ)+1)))^2) *
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  classical
  let J' : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) J'
  let A' (z : Fin (M+1) × Fin (M+1)) (w : GraphFKEdge V E M → Bool) :=
    w (.inr (x,z.1)) = false ∧ w (.inr (x,z.2)) = false
  let b := 1-Real.exp (-2*g/((M:ℝ)+1))
  have hJ' := graphFKCoupling_nonneg M J g hg hJ (V := V)
  calc
    _ ≤ ∑ z ∈ P, mass (fun w => A w ∧ A' z w) :=
      orderedFKEventMass_exists_le_sum _ _ _ hJ' P A A'
    _ ≤ ∑ _z ∈ P, b^2*mass A := by
      apply Finset.sum_le_sum
      intro z hz
      let u : GraphFKEdge V E M := .inr (x,z.1)
      let v : GraphFKEdge V E M := .inr (x,z.2)
      have huv : u ≠ v := fun hv => hP z hz (congrArg Prod.snd (Sum.inr.inj hv))
      have h := (orderedFKEventMass_allClosed_bounds (graphFKSrc s) (graphFKDst d) J' hJ'
        A {u,v} (fun e he => by
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl
          · exact hRead z.1
          · exact hRead z.2)).2
      have he : (∏ t ∈ ({u,v} : Finset (GraphFKEdge V E M)), (1-orderedFKOpenLower (J' t))) = b^2 := by
        rw [Finset.prod_insert (by simpa using huv),Finset.prod_singleton,pow_two]
        simp only [J',u,v,b,orderedFKOpenLower_temporal_rate M J g hg]
      rw [he] at h
      have hcongr : (fun w => A w ∧ A' z w) =
          (fun w => A w ∧ orderedFKAllValue ({u,v} : Finset (GraphFKEdge V E M)) false w) := by
        funext w
        apply propext
        simp [orderedFKAllValue,A',u,v]
      change mass (fun w => A w ∧ A' z w) ≤ _
      rw [hcongr]
      exact h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]


omit [Fintype V] [Fintype E] in
def orderedMeshShortPairs (M k : ℕ) (hk : k ≤ M) :
    Finset (Fin (M+1) × Fin (M+1)) :=
  (Finset.univ : Finset (Fin (M+1) × Fin k)).image fun z =>
    (z.1,z.1 + (⟨z.2.val+1,by omega⟩ : Fin (M+1)))

omit [Fintype V] [Fintype E] in
theorem orderedMeshShortPairs_distinct (M k : ℕ) (hk : k ≤ M)
    (z : Fin (M+1) × Fin (M+1)) (hz : z ∈ orderedMeshShortPairs M k hk) :
    z.1 ≠ z.2 := by
  obtain ⟨⟨t,j⟩,_,rfl⟩ := Finset.mem_image.mp hz
  intro he
  have he' : (0 : Fin (M+1)) = (⟨j.val+1,by omega⟩ : Fin (M+1)) := by
    apply add_left_cancel (a := t)
    simpa only [add_zero] using he
  have := congrArg Fin.val he'
  simp at this

omit [Fintype V] [Fintype E] in
theorem orderedMeshShortPairs_card_le (M k : ℕ) (hk : k ≤ M) :
    (orderedMeshShortPairs M k hk).card ≤ (M+1)*k := by
  unfold orderedMeshShortPairs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

/-- A short oriented gap between distinct deaths costs at most
(4g^2k/(M+1)) in the actual mesh law, conditionally off the column.
The physical cutoff is therefore the time length k/(M+1), rather than
the number of discretization cells. -/
theorem orderedFKMeshShortPairs_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (x : V)
    (k : ℕ) (hk : k ≤ M)
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ t, orderedFKDoesNotRead A (.inr (x,t))) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ orderedMeshTemporalDefect x (orderedMeshShortPairs M k hk) w) ≤
      (4*g^2*((k:ℝ)/((M:ℝ)+1))) *
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  let N : ℝ := (M:ℝ)+1
  let a : ℝ := 2*g/N
  have hn : 0 < N := by dsimp [N]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hExp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hBound : 1-Real.exp (-a) ≤ a := by linarith only [Real.add_one_le_exp (-a)]
  have hSquare : (1-Real.exp (-a))^2 ≤ a^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hExp) hBound _
  have hN : ((orderedMeshShortPairs M k hk).card:ℝ) ≤ N*(k:ℝ) := by
    dsimp [N]
    exact_mod_cast orderedMeshShortPairs_card_le M k hk
  have hProd := mul_le_mul hN hSquare (sq_nonneg _) (by positivity : 0 ≤ N*(k:ℝ))
  have hCalc : N*(k:ℝ)*a^2 = 4*g^2*((k:ℝ)/N) := by
    dsimp [a]
    field_simp
    ring
  rw [hCalc,show -a = -2*g/((M:ℝ)+1) by dsimp [a,N]; ring] at hProd
  exact (orderedFKMeshTemporalDefect_le s d J g hJ hg x _ (orderedMeshShortPairs_distinct M k hk) A hRead).trans
    (mul_le_mul_of_nonneg_right hProd (orderedFKEventMass_nonneg _ _ _
      (graphFKCoupling_nonneg M J g hg hJ) _))

end TFIMCKG
