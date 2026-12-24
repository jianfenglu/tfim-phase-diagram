module
public import TFIMCKG.OrderedAnnulusWindowFactors
public import TFIMCKG.OrderedAnnulusNestedExposure

/-! A volume- and mesh-uniform first moment bound on the death count
of one actual old-frontier rod. The bound is valid under every
outside-only context; no Poisson independence is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V : Type*} [Fintype E] [Fintype V]

def orderedAnnulusClockDeaths (M : ℕ) (x : V) (a : GraphFKEdge V E M → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (M+1) => a (.inr (x,t))=false).card

theorem orderedAnnulusClockDeaths_weighted (M : ℕ) (s d : E → V) (J : E → ℝ)
    (g : ℝ) (hJ : ∀ e, 0 ≤ J e) (hg : 0<g) (x : V)
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hA : ∀ t, orderedFKDoesNotRead A (.inr (x,t))) :
    (∑ a, if A a then
      fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) a *
        (orderedAnnulusClockDeaths M x a:ℝ) else 0) ≤
      (2*g)*orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  let k := graphFKCoupling (V:=V) M J g
  let src := graphFKSrc (M:=M) s
  let dst := graphFKDst (M:=M) d
  let W := fkFreeBondMarginal src dst k
  let Z := orderedFKEventMass src dst k A
  let c := 2*g/((M:ℝ)+1)
  have hk := graphFKCoupling_nonneg (V:=V) M J g hg hJ
  have hZ : 0 ≤ Z := by
    unfold Z orderedFKEventMass
    exact Finset.sum_nonneg (fun a _ => by split <;> simp [fkFreeBondMarginal_nonneg src dst k hk a])
  have hOne (t : Fin (M+1)) : orderedFKEventMass src dst k
      (fun a => A a ∧ a (.inr (x,t))=false) ≤ c*Z := by
    have h := orderedFKEventMass_closed_le src dst k hk A (.inr (x,t)) (hA t)
    change _ ≤ (1-orderedFKOpenLower (graphFKCoupling M J g (.inr (x,t))))*Z at h
    rw [orderedFKOpenLower_temporal_rate M J g hg] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hZ
    change 1-Real.exp (-2*g/((M:ℝ)+1)) ≤ 2*g/((M:ℝ)+1)
    have he : -2*g/((M:ℝ)+1) = -(2*g/((M:ℝ)+1)) := by ring
    rw [he]
    linarith only [Real.add_one_le_exp (-(2*g/((M:ℝ)+1)))]
  have hCount (a : GraphFKEdge V E M → Bool) :
      (if A a then W a*(orderedAnnulusClockDeaths M x a:ℝ) else 0) =
        ∑ t : Fin (M+1), if A a ∧ a (.inr (x,t))=false then W a else 0 := by
    by_cases ha : A a
    · unfold orderedAnnulusClockDeaths
      rw [ite_eq_left ha]
      simp only [ha,true_and]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]
    · simp [ha]
  change (∑ a, if A a then W a*(orderedAnnulusClockDeaths M x a:ℝ) else 0) ≤ (2*g)*Z
  simp_rw [hCount]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (M+1)))) (fun t _ => hOne t)
  calc
    _ = ∑ t : Fin (M+1), orderedFKEventMass src dst k (fun a => A a ∧ a (.inr (x,t))=false) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold orderedFKEventMass
      apply Finset.sum_congr
      · ext a
        simp
      · intro a _
        by_cases ha : A a ∧ a (.inr (x,t))=false <;> simp [ha,W]
    _ ≤ ∑ _ : Fin (M+1), c*Z := h
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold c
      push_cast
      have hM : (M:ℝ)+1 ≠ 0 := by positivity
      field_simp

end TFIMCKG
