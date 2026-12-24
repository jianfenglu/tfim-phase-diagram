module
public import TFIMCKG.OrderedAnnulusFirstLayer
public import TFIMCKG.OrderedAnnulusEntryBridges
public import TFIMCKG.OrderedFKMeshCorridorRates
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Literal mesh bridge-window lengths and temporal clearance rates.
The two contact columns may coincide; we pay the same uniform
product lower bound, without claiming two independent rod events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

local instance (priority := high) orderedAnnulusWindowFactorDecEq (V E : Type*) (M : ℕ) :
    DecidableEq (GraphFKEdge V E M) := Classical.decEq _

theorem orderedAnnulus_windowLinear {K v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1-Real.exp (-K))*v ≤ 1-Real.exp (-(K*v)) := by
  have hc := convexOn_exp.2 (Set.mem_univ (-K)) (Set.mem_univ (0:ℝ))
    hv₀ (sub_nonneg.mpr hv₁) (show v+(1-v)=1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have h : v * -K = -(K*v) := by ring
  rw [h] at hc
  linarith

theorem orderedAnnulus_meshWindowFraction_mem_Icc (M : ℕ) (I : Finset (Fin (M+1))) :
    (I.card:ℝ)/((M:ℝ)+1) ∈ Set.Icc 0 1 := by
  have h : (I.card:ℝ) ≤ (M:ℝ)+1 := by
    have ht := Finset.card_le_univ I
    rw [Fintype.card_fin] at ht
    exact_mod_cast ht
  exact ⟨by positivity,(div_le_one (by positivity)).mpr h⟩

theorem orderedAnnulus_windowSum {E V : Type*} (M : ℕ) (K : E → ℝ) (g : ℝ)
    (e : E) (I : Finset (Fin (M+1))) :
    (∑ f ∈ orderedMeshBridgeCells M V e I, graphFKCoupling M K g f) =
      K e*((I.card:ℝ)/((M:ℝ)+1)) := by
  rw [orderedMeshBridgeCells,Finset.sum_map]
  change (∑ _t ∈ I,K e / ((M+1:ℕ):ℝ)) = _
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem orderedAnnulus_clearColumnProduct {E V : Type*} (M : ℕ) (K : E → ℝ) (g : ℝ)
    (hg : 0 < g) (x : V) :
    (∏ f ∈ orderedMeshTimeCells M E x, orderedFKOpenLower (graphFKCoupling M K g f)) =
      Real.exp (-2*g) := by
  unfold orderedMeshTimeCells
  rw [Finset.prod_map]
  change (∏ t : Fin (M+1),orderedFKOpenLower (graphFKCoupling M K g (.inr (x,t)))) = _
  simp only [orderedFKOpenLower_temporal_rate M K g hg]
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  field_simp

theorem orderedAnnulus_clearTwoColumnsProduct_ge {E V : Type*} (M : ℕ) (K : E → ℝ) (g : ℝ)
    (hg : 0 < g) (x y : V) :
    Real.exp (-4*g) ≤
      (∏ f ∈ orderedMeshTimeCells M E x ∪ orderedMeshTimeCells M E y,
        orderedFKOpenLower (graphFKCoupling M K g f)) := by
  by_cases hxy : x=y
  · subst y
    rw [Finset.union_self,orderedAnnulus_clearColumnProduct M K g hg x]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hDis : Disjoint (orderedMeshTimeCells M E x) (orderedMeshTimeCells M E y) := by
      apply Finset.disjoint_left.mpr
      intro f hx hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,_,he⟩ := Finset.mem_map.mp hy
      exact hxy ((congrArg Prod.fst (Sum.inr.inj he)).symm)
    rw [Finset.prod_union hDis,orderedAnnulus_clearColumnProduct M K g hg x,
      orderedAnnulus_clearColumnProduct M K g hg y,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

end TFIMCKG
