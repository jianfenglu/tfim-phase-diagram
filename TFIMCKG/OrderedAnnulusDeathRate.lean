module
public import TFIMCKG.OrderedAnnulusNestedExposure
public import TFIMCKG.OrderedAnnulusWindowFactors

/-! The small-total-contact death trial from Proposition 3.7.
All inward bridges of the label are closed with the exact
exp(-2 K V) lower rate, uniformly under prior exterior exposure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V : Type*} [Fintype E] [Fintype V]

theorem orderedAnnulusWindow_disjoint {M : ℕ} {e f : E} (hef : e ≠ f)
    (I J : Finset (Fin (M+1))) :
    Disjoint (orderedMeshBridgeCells M V e I) (orderedMeshBridgeCells M V f J) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hz'
  exact hef ((congrArg Prod.fst (Sum.inl.inj hu)).symm)

def orderedAnnulusDyingSupport (M : ℕ) (B : Finset E)
    (I : E → Finset (Fin (M+1))) : Finset (GraphFKEdge V E M) :=
  B.biUnion fun e => orderedMeshBridgeCells M V e (I e)

def orderedAnnulusContactLength (M : ℕ) (B : Finset E)
    (I : E → Finset (Fin (M+1))) : ℝ :=
  ∑ e ∈ B, ((I e).card:ℝ)/((M:ℝ)+1)

theorem orderedAnnulusDyingSupport_total (M : ℕ) (B : Finset E)
    (I : E → Finset (Fin (M+1))) (K g : ℝ) :
    (∑ f ∈ (orderedAnnulusDyingSupport (V:=V) M B I), graphFKCoupling M (fun _ => K) g f) =
      K*orderedAnnulusContactLength M B I := by
  unfold orderedAnnulusDyingSupport orderedAnnulusContactLength
  rw [Finset.sum_biUnion (fun e _ f _ hef => orderedAnnulusWindow_disjoint hef (I e) (I f))]
  simp_rw [orderedAnnulus_windowSum]
  rw [Finset.mul_sum]

theorem orderedAnnulusDying_trial (M : ℕ) (s d : E → V) (B : Finset E)
    (I : E → Finset (Fin (M+1))) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g)
      (orderedAnnulusDyingSupport M B I) (orderedFKAllValue (orderedAnnulusDyingSupport M B I) false)
      (Real.exp (-2*K*orderedAnnulusContactLength M B I)) := by
  have h := orderedFKUniformTrial_allClosed (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M (fun _ => K) g)
    (graphFKCoupling_nonneg M _ _ hg (fun _ => hK)) (orderedAnnulusDyingSupport (V:=V) M B I)
  rw [orderedAnnulusDyingSupport_total] at h
  simpa only [mul_assoc] using h

theorem orderedAnnulusDying_shortRate (M : ℕ) (s d : E → V) (B : Finset E)
    (I : E → Finset (Fin (M+1))) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hL : orderedAnnulusContactLength M B I ≤ 1) :
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g)
      (orderedAnnulusDyingSupport M B I) (orderedFKAllValue (orderedAnnulusDyingSupport M B I) false)
      (Real.exp (-2*K)) := by
  intro A hA
  have h := orderedAnnulusDying_trial M s d B I K g hK hg A hA
  have hM : 0 ≤ orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g) A := by
    unfold orderedFKEventMass
    exact Finset.sum_nonneg (fun a _ => by split <;> simp [fkFreeBondMarginal_nonneg _ _
      _ (graphFKCoupling_nonneg M _ _ hg (fun _ => hK)) a])
  have he : Real.exp (-2*K) ≤ Real.exp (-2*K*orderedAnnulusContactLength M B I) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hL hK]
  exact (mul_le_mul_of_nonneg_right he hM).trans h

end TFIMCKG
