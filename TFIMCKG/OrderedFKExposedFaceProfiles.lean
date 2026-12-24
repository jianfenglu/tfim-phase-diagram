module
public import TFIMCKG.OrderedFKExposedFaceBatch

/-! Summing over actual exposed profiles. The successful contact
corridors may be chosen after exposure; no deterministic choice of
corridors working for all configurations is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X C : Type*} [Fintype V] [Fintype E]

theorem orderedFKEventMass_profile_sum [Fintype X] (s d : E → V) (J : E → ℝ)
    (profile : (E → Bool) → X) (A : (E → Bool) → Prop) :
    orderedFKEventMass s d J A =
      ∑ x : X, orderedFKEventMass s d J (fun w => A w ∧ profile w = x) := by
  classical
  unfold orderedFKEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (profile w)]
  · by_cases hw : A w <;> simp [hw]
  · intro x _ hn
    simp [Ne.symm hn]
  · simp

/-- Probability of no face arm after summing over the exposed
geometry. Arbitrary dependence between corridors and previously
exposed bonds is allowed, provided that the selected supports are
disjoint and still fresh on their common profile event. -/
theorem orderedFKMeshExposedFace_profile_noArm_le {M : ℕ} [Fintype X]
    (s d : E → V) (J : E → ℝ) (g : ℝ) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (profile : (GraphFKEdge V E M → Bool) → X) (good : X → Prop)
    (arm : (GraphFKEdge V E M → Bool) → Prop) (n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hCert : ∀ x, good x → ∃ (D : Finset C) (S : C → Finset V) (F : C → Finset E)
      (I : C → E → Finset (Fin (M+1))), n ≤ D.card ∧
      (∀ i ∈ D, ∀ e ∈ orderedMeshCorridorSupport M (S i) (F i) (I i),
        orderedFKDoesNotRead (fun w => profile w = x) e) ∧
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint
        (orderedMeshCorridorSupport M (S i) (F i) (I i))
        (orderedMeshCorridorSupport M (S j) (F j) (I j))) ∧
      (∀ i ∈ D, p ≤ orderedMeshCorridorRate M (S i) (F i) (I i) J g) ∧
      (∀ i ∈ D, ∀ w, profile w = x → orderedMeshCorridorSuccess (S i) (F i) (I i) w → arm w)) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (fun w => ¬arm w) ≤
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => ¬good (profile w)) +
      (1-p)^n * fkFreePartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) := by
  classical
  let J' : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) J'
  have hJ' := graphFKCoupling_nonneg M J g hg hJ (V := V)
  let A (x : X) := fun w => profile w = x
  have hpart := orderedFKEventMass_profile_sum (graphFKSrc s) (graphFKDst d) J' profile (fun w => ¬arm w)
  have hbad := orderedFKEventMass_profile_sum (graphFKSrc s) (graphFKDst d) J' profile
    (fun w => ¬good (profile w))
  have hZ := orderedFKEventMass_profile_sum (graphFKSrc s) (graphFKDst d) J' profile (fun _ => True)
  change mass (fun w => ¬arm w) = ∑ x : X, mass (fun w => ¬arm w ∧ A x w) at hpart
  change mass (fun w => ¬good (profile w)) = ∑ x : X, mass (fun w => ¬good (profile w) ∧ A x w) at hbad
  change mass (fun _ => True) = ∑ x : X, mass (fun w => True ∧ A x w) at hZ
  have hZ' : mass (fun _ => True) = fkFreePartition (graphFKSrc s) (graphFKDst d) J' := by
    simp only [mass,orderedFKEventMass,ite_true,fkFreePartition]
  change mass (fun w => ¬arm w) ≤ mass (fun w => ¬good (profile w)) +
    (1-p)^n * fkFreePartition (graphFKSrc s) (graphFKDst d) J'
  rw [← hZ',hpart,hbad,hZ,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : good x
  · obtain ⟨D,S,F,I,hD,hRead,hDisj,hRate,hFinish⟩ := hCert x hx
    have hs := orderedFKMeshExposedFace_noArm_le s d J g hJ hg D S F I
      (A x) arm hRead hDisj p hp' hRate hFinish
    have ht : (1-p)^D.card ≤ (1-p)^n :=
      pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) hD
    have hA : 0 ≤ mass (A x) := orderedFKEventMass_nonneg _ _ _ hJ' _
    have hs' : mass (fun w => ¬arm w ∧ A x w) ≤ (1-p)^n * mass (A x) := by
      rw [show (fun w => ¬arm w ∧ A x w) = (fun w => A x w ∧ ¬arm w) by
        funext w; exact propext and_comm]
      exact hs.trans (mul_le_mul_of_nonneg_right ht hA)
    have hT : mass (fun w => True ∧ A x w) = mass (A x) :=
      congrArg mass (funext fun w => propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩)
    change _ ≤ mass _ + (1-p)^n * mass _
    rw [hT]
    exact hs'.trans (le_add_of_nonneg_left (orderedFKEventMass_nonneg _ _ _ hJ' _))
  · apply le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp') _)
        (orderedFKEventMass_nonneg _ _ _ hJ' _)))
    apply orderedFKEventMass_mono _ _ _ hJ'
    intro w hw
    exact ⟨fun hg' => hx (hw.2 ▸ hg'),hw.2⟩

end TFIMCKG
