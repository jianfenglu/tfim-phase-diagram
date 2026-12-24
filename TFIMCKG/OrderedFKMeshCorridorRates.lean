module
public import TFIMCKG.OrderedFKDisjointTrials
public import TFIMCKG.OrderedCorridorConnectivity

/-! Literal finite-mesh rates for the corridor mechanism. A clear
physical column costs exp(-2g) at every mesh; a bridge in a set of
time cells pays the total physical length of those cells. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

def orderedMeshTimeCells (M : ℕ) (E : Type*) (x : V) : Finset (GraphFKEdge V E M) :=
  Finset.univ.map ⟨fun t => .inr (x,t),fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

def orderedMeshBridgeCells (M : ℕ) (V : Type*) (e : E) (I : Finset (Fin (M+1))) :
    Finset (GraphFKEdge V E M) :=
  I.map ⟨fun t => .inl (e,t),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

omit [Fintype V] [Fintype E] in
theorem orderedMeshTimeCells_char (M : ℕ) (x : V) (w : GraphFKEdge V E M → Bool) :
    orderedFKAllValue (orderedMeshTimeCells M E x) true w ↔ orderedMeshClearColumn w x := by
  constructor
  · intro h t
    exact h _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  · intro h e he
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp he
    exact h t

omit [Fintype V] [Fintype E] in
theorem orderedMeshBridgeCells_char (M : ℕ) (e : E) (I : Finset (Fin (M+1)))
    (w : GraphFKEdge V E M → Bool) :
    orderedFKSomeOpen (orderedMeshBridgeCells M V e I) w ↔ orderedMeshBridgeIn w e I := by
  constructor
  · rintro ⟨z,hz,ho⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨t,ht,ho⟩
  · rintro ⟨t,ht,ho⟩
    exact ⟨.inl (e,t), Finset.mem_map.mpr ⟨t,ht,rfl⟩,ho⟩

omit [Fintype V] [Fintype E] in
theorem orderedFKOpenLower_temporal_rate (M : ℕ) (J : E → ℝ) (g : ℝ) (hg : 0 < g)
    (x : GraphFKVertex V M) :
    orderedFKOpenLower (graphFKCoupling M J g (.inr x)) =
      Real.exp (-2*g / ((M:ℝ)+1)) := by
  have he := graphMeshTrotterOpen_temporal M J g hg x
  unfold graphMeshTrotterOpen at he
  have hEq : Real.exp (-2*graphFKCoupling M J g (.inr x)) = Real.tanh (g / ((M:ℝ)+1)) := by
    linarith only [he]
  let t := g / ((M:ℝ)+1)
  unfold orderedFKOpenLower
  rw [hEq]
  change (1-Real.tanh t)/(1+Real.tanh t) = _
  have h₀ := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hL : 1-Real.sinh t/Real.cosh t = Real.exp (-t)/Real.cosh t := by
    rw [← Real.cosh_sub_sinh]
    field_simp
  have hR : 1+Real.sinh t/Real.cosh t = Real.exp t/Real.cosh t := by
    rw [← Real.cosh_add_sinh]
    field_simp
  rw [hL,hR,div_div_div_cancel_right₀ h₀,← Real.exp_sub]
  congr 1
  dsimp [t]
  ring

theorem orderedFKMeshClearColumn_trial (M : ℕ) (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (x : V) :
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshTimeCells M E x) (fun w => orderedMeshClearColumn w x) (Real.exp (-2*g)) := by
  let S := orderedMeshTimeCells M E x
  have h := orderedFKUniformTrial_allOpen (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (graphFKCoupling_nonneg M J g hg hJ) S
  have hS : (∏ e ∈ S, orderedFKOpenLower (graphFKCoupling M J g e)) = Real.exp (-2*g) := by
    unfold S orderedMeshTimeCells
    rw [Finset.prod_map]
    change (∏ t : Fin (M+1), orderedFKOpenLower (graphFKCoupling M J g (.inr (x,t)))) = _
    simp only [orderedFKOpenLower_temporal_rate M J g hg]
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hS] at h
  intro A hA
  exact (h A hA).trans_eq (orderedFKEventMass_congr _ _ _ _ _ (fun w =>
    (Iff.rfl : A w ↔ A w).and (orderedMeshTimeCells_char M x w)))

theorem orderedFKMeshBridgeIn_trial (M : ℕ) (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (e : E) (I : Finset (Fin (M+1))) :
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshBridgeCells M V e I) (fun w => orderedMeshBridgeIn w e I)
      (1-Real.exp (-(J e*((I.card:ℝ)/((M:ℝ)+1))))) := by
  let S := orderedMeshBridgeCells M V e I
  have h := orderedFKUniformTrial_someOpen (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (graphFKCoupling_nonneg M J g hg hJ) S
  have hS : (∑ z ∈ S, graphFKCoupling M J g z) = J e*((I.card:ℝ)/((M:ℝ)+1)) := by
    unfold S orderedMeshBridgeCells
    rw [Finset.sum_map]
    change (∑ _t ∈ I,J e / ((M+1:ℕ):ℝ)) = _
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [hS] at h
  intro A hA
  exact (h A hA).trans_eq (orderedFKEventMass_congr _ _ _ _ _ (fun w =>
    (Iff.rfl : A w ↔ A w).and (orderedMeshBridgeCells_char M e I w)))

end TFIMCKG
