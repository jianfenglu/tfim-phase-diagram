module
public import TFIMCKG.CriticalSimonThermal
public import TFIMCKG.OrderedFKMeshCorridorRates
/-! Short-window goodness in the literal finite one-ghost Trotter graph.
No full-circle good-column probability is used at large transverse field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def fieldSlabTimes (M m : ℕ) : Finset (Fin (M+1)) :=
  Finset.univ.filter (fun t => t.val < m)

theorem fieldSlabTimes_card {M m : ℕ} (h : m ≤ M+1) :
    (fieldSlabTimes M m).card = m := by
  let f : Fin m ↪ Fin (M+1) := ⟨Fin.castLE h,fun _ _ he => Fin.ext (congrArg (fun t : Fin (M+1) => t.val) he)⟩
  have he : fieldSlabTimes M m = Finset.univ.map f := by
    ext t
    simp only [fieldSlabTimes,Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro ht
      exact ⟨⟨t.val,ht⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def fieldSlabRodCells (M m : ℕ) (x : V) : Finset (GhostTrotterEdge V E H M) :=
  (fieldSlabTimes M m).map
    ⟨fun t => .inl (.inr (x,t)),fun _ _ he=>congrArg Prod.snd (Sum.inr.inj (Sum.inl.inj he))⟩

def fieldSlabBridgeCells (M m : ℕ) (e : E) : Finset (GhostTrotterEdge V E H M) :=
  (fieldSlabTimes M m).map
    ⟨fun t => .inl (.inl (e,t)),fun _ _ he=>congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj he))⟩

def fieldSlabGhostCells (M m : ℕ) (e : H) : Finset (GhostTrotterEdge V E H M) :=
  (fieldSlabTimes M m).map
    ⟨fun t => .inr (e,t),fun _ _ he=>congrArg Prod.snd (Sum.inr.inj he)⟩

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabGhostCoupling_nonneg (M : ℕ) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e)
    (z : GhostTrotterEdge V E H M) :
    0 ≤ ghostTrotterStrength M J g B z := by
  cases z with
  | inl z => exact graphFKCoupling_nonneg M J g hg hJ z
  | inr z => exact div_nonneg (hB z.1) (by positivity)

theorem fieldSlabRod_trial (M m : ℕ) (hm : m ≤ M+1)
    (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e) (x : V) :
    let C := fieldSlabRodCells (E:=E) (H:=H) M m x
    orderedFKUniformTrial (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
      C (orderedFKAllValue C true) (Real.exp (-2*g*((m:ℝ)/((M:ℝ)+1)))) := by
  intro C
  have h := orderedFKUniformTrial_allOpen (ghostTrotterSrc (n:=M) s h) (ghostTrotterDst (H:=H) d)
    (ghostTrotterStrength M J g B) (fieldSlabGhostCoupling_nonneg M J B g hg hJ hB) C
  have he : (∏ e ∈ C, orderedFKOpenLower (ghostTrotterStrength M J g B e)) =
      Real.exp (-2*g*((m:ℝ)/((M:ℝ)+1))) := by
    unfold C fieldSlabRodCells
    rw [Finset.prod_map]
    change (∏ t ∈ fieldSlabTimes M m, orderedFKOpenLower (graphFKCoupling M J g (.inr (x,t)))) = _
    simp_rw [orderedFKOpenLower_temporal_rate M J g hg]
    rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, fieldSlabTimes_card hm]
    congr 1
    ring
  rwa [he] at h

theorem fieldSlabBridge_trial (M m : ℕ) (hm : m ≤ M+1)
    (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e) (e : E) :
    let C := fieldSlabBridgeCells (V:=V) (H:=H) M m e
    orderedFKUniformTrial (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
      C (orderedFKSomeOpen C) (1-Real.exp (-(J e*((m:ℝ)/((M:ℝ)+1))))) := by
  intro C
  have h := orderedFKUniformTrial_someOpen (ghostTrotterSrc (n:=M) s h) (ghostTrotterDst (H:=H) d)
    (ghostTrotterStrength M J g B) (fieldSlabGhostCoupling_nonneg M J B g hg hJ hB) C
  have he : (∑ z ∈ C, ghostTrotterStrength M J g B z) = J e*((m:ℝ)/((M:ℝ)+1)) := by
    unfold C fieldSlabBridgeCells
    rw [Finset.sum_map]
    change (∑ _t ∈ fieldSlabTimes M m,J e / ((M+1:ℕ):ℝ)) = _
    rw [Finset.sum_const,nsmul_eq_mul,fieldSlabTimes_card hm,Nat.cast_add,Nat.cast_one]
    ring
  rwa [he] at h

theorem fieldSlabGhost_trial (M m : ℕ) (hm : m ≤ M+1)
    (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e) (e : H) :
    let C := fieldSlabGhostCells (V:=V) (E:=E) M m e
    orderedFKUniformTrial (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
      C (orderedFKSomeOpen C) (1-Real.exp (-(B e*((m:ℝ)/((M:ℝ)+1))))) := by
  intro C
  have h := orderedFKUniformTrial_someOpen (ghostTrotterSrc (n:=M) s h) (ghostTrotterDst (H:=H) d)
    (ghostTrotterStrength M J g B) (fieldSlabGhostCoupling_nonneg M J B g hg hJ hB) C
  have he : (∑ z ∈ C, ghostTrotterStrength M J g B z) = B e*((m:ℝ)/((M:ℝ)+1)) := by
    unfold C fieldSlabGhostCells
    rw [Finset.sum_map]
    change (∑ _t ∈ fieldSlabTimes M m,B e / ((M:ℝ)+1)) = _
    rw [Finset.sum_const,nsmul_eq_mul,fieldSlabTimes_card hm]
    ring
  rwa [he] at h

end TFIMCKG
