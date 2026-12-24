module

public import TFIMCKG.NewResults.Local.Shell

/-!
# Multiple disjoint trials

Appendix J.9.4, L5400–5411. Each confined failure is local to its
shell and its incident parity edges. Thus all tests in other shells
can be retained when exposing the current donor and opening its two
contact rods.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- Keep the parity and reserve coordinates separate when conditioning. -/
def jointDonorProb (A : (E → Bool) × (E → Bool) → Prop) :=
  jointMass s d J A / ∑ t, jointDonorWeight s d J t

theorem jointDonorProb_eq (A : (E → Bool) → Prop) :
    jointDonorProb s d J (fun t => A (t.1 ⊔ t.2)) = donorMass s d J A :=
  (donorMass_eq_joint s d J A).symm

variable {J}

theorem jointDonorProb_split (A C : (E → Bool) × (E → Bool) → Prop) :
    jointDonorProb s d J A = jointDonorProb s d J (fun t => A t ∧ C t) +
      jointDonorProb s d J (fun t => A t ∧ ¬ C t) := by
  unfold jointDonorProb jointMass
  rw [← add_div,orderedMeasuredEventMass_split _ A C]

theorem jointDonorProb_iterate [Fintype V] {ℓ : ℕ} {p : ℝ} (hJ : 0 ≤ J) (hp : 0 ≤ p)
    (A : (E → Bool) × (E → Bool) → Prop) (B : Fin ℓ → (E → Bool) × (E → Bool) → Prop)
    (ha : ∀ t, A t → ∀ i, B i t)
    (h : ∀ i (T : Finset (Fin ℓ)), i ∉ T →
      jointMass s d J (fun t => (∀ j ∈ T, B j t) ∧ B i t) ≤
        p * jointMass s d J (fun t => ∀ j ∈ T, B j t)) :
    jointDonorProb s d J A ≤ p ^ ℓ := by
  have hμ := jointDonorWeight_nonneg s d J hJ
  have ht := orderedMeasuredEventMass_iterate hμ hp Finset.univ B (fun i _ T _ => h i T)
  rw [Finset.card_univ,Fintype.card_fin] at ht
  have hpos : 0 < ∑ t, jointDonorWeight s d J t := by
    rw [sum_jointDonorWeight]
    exact sum_cycleMass_pos _ _ _
  exact (div_le_iff₀ hpos).mpr ((orderedMeasuredEventMass_mono _ hμ
    (fun t ha' i _ => ha t ha' i)).trans ht)

variable {w n M ℓ : ℕ} [NeZero w] [NeZero n]
  {z : CylinderVertex w n} {A B : Set (CylinderVertex w n)} {K g ρ : ℝ}

/-- Free donor estimates on disjoint shells at one fixed mesh. -/
structure ShellArray (K g ρ : ℝ) (M ℓ : ℕ) (z : CylinderVertex w n) where
  region : Fin ℓ → Set (CylinderVertex w n)
  donor : Fin ℓ → Set (CylinderMeshEdge w n M)
  disjoint : ∀ i j, i ≠ j → Disjoint (region i) (region j)
  outer : ∀ i a, a ∈ region i → OuterFree z a
  inside : ∀ i e, e ∈ donor i →
    (graphFKSrc cylinderSrc e).1 ∈ region i ∧ (graphFKDst cylinderDst e).1 ∈ region i
  bias : ∀ i, ShellBias K g ρ z (donor i)

/-- Every parity component meeting a donor stays in its shell. -/
def ShellArray.confined (L : ShellArray K g ρ M ℓ z) (Q : CylinderMeshEdge w n M → Bool) : Prop :=
  ∀ i, donorConfined (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (L.donor i) (Prod.fst ⁻¹' L.region i) Q

theorem ShellArray.failure (hK : 0 ≤ K) (hg : 0 < g) (hρ : ρ ≤ 1)
    (hw : 2 ≤ w) (hA : ChartArm z A) (hB : ChartArm z B) (L : ShellArray K g ρ M ℓ z) :
    jointDonorProb (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
      (fun t => ¬ Weld z A B (t.1 ⊔ t.2) ∧ L.confined t.1) ≤
        (1-ρ*Real.exp (-8*g))^ℓ := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w n) M
      (cylinderCoupling (w := w) (h := n) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have hp : 0 ≤ 1-ρ*Real.exp (-8*g) :=
    sub_nonneg.mpr ((mul_le_of_le_one_left (Real.exp_pos _).le hρ).trans
      (Real.exp_le_one_iff.mpr (by linarith only [hg])))
  refine jointDonorProb_iterate _ _ hJ hp _
    (fun i t => shellMiss (L.donor i) (L.region i) A B t.1 t.2) ?_ ?_
  · exact fun t ht i => ⟨ht.2 i, fun h => ht.1 (h.weld fun a ha => (L.outer i a ha).2.1)⟩
  intro i T hi
  refine (L.bias i).trial hK hg hw hA hB (L.outer i)
    (fun Q ω => ∀ j ∈ T, shellMiss (L.donor j) (L.region j) A B Q ω) ?_ ?_
  · intro Q R ω he h j hj
    refine (h j hj).congr fun e h' => he e (fun hd => ?_)
    have hdis := Set.disjoint_left.mp (L.disjoint i j (by rintro rfl; contradiction))
    exact h'.elim (hdis (L.inside i e hd).1) (hdis (L.inside i e hd).2)
  · intro Q U hu r hr t ω b
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    exact shellMiss.offRods (T := U) (fun a ha => Set.disjoint_left.mp
      (L.disjoint i j (by rintro rfl; contradiction)) (hu a ha)) r hr t ω b

end TFIMCKG
