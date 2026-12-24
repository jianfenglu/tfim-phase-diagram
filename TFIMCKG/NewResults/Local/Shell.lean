module

public import TFIMCKG.NewResults.Local.Hits
public import TFIMCKG.NewResults.Local.Favorable
public import TFIMCKG.NewResults.Local.Reserve
public import TFIMCKG.NewResults.Lift.Welding

/-!
# A shell trial in the actual product law

Appendix J.9.4, p. 141, L5400–5411. The estimate bounds confinement
and failure together. The result is uniform over the shapes of both
arms, and the exterior test may depend on both random graphs.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

def jointDonorWeight (t : (E → Bool) × (E → Bool)) :=
  cycleMass s d J t.1 * reserveWeight J t.2

theorem jointDonorWeight_nonneg (hJ : 0 ≤ J) (t) : 0 ≤ jointDonorWeight s d J t :=
  mul_nonneg (cycleMass_nonneg _ _ _ hJ _) (reserveWeight_nonneg _ _)

theorem sum_jointDonorWeight :
    ∑ t, jointDonorWeight s d J t = ∑ Q, cycleMass s d J Q := by
  rw [Fintype.sum_prod_type]
  simp only [jointDonorWeight,← Finset.mul_sum,sum_reserveWeight,mul_one]

theorem donorMass_eq_joint (A : (E → Bool) → Prop) :
    donorMass s d J A = orderedMeasuredEventMass (jointDonorWeight s d J)
      (fun t => A (t.1 ⊔ t.2)) / ∑ t, jointDonorWeight s d J t := by
  rw [sum_jointDonorWeight,orderedMeasuredEventMass,Fintype.sum_prod_type]
  simp only [donorMass,jointDonorWeight,Finset.mul_sum,mul_ite,mul_one,mul_zero]

def jointMass (A : (E → Bool) × (E → Bool) → Prop) :=
  orderedMeasuredEventMass (jointDonorWeight s d J) A

theorem jointDonorWeight_trial [inst : DecidableEq E] [Fintype V] [DecidableEq V] {J : E → ℝ}
    (hJ : 0 ≤ J) (D : Set E) (S : Set V) (p : E → Bool) {ρ q : ℝ}
    (hb : signedRatio s d (fun e => if e ∈ D then J e else 0) p ≤ 1 - 2*ρ)
    (hq : 0 ≤ q) (H B : (E → Bool) → (E → Bool) → Prop)
    (hH : ∀ Q R ω, (∀ e, e ∉ D → R e = Q e) → H Q ω → H R ω)
    (hf : ∀ Q, (donorConfined s d D S Q → shellOdd s d S p Q) →
      q * orderedMeasuredEventMass (reserveWeight J) (H Q) ≤
        orderedMeasuredEventMass (reserveWeight J) (fun ω => H Q ω ∧ ¬B Q ω)) :
    jointMass s d J (fun t => H t.1 t.2 ∧ B t.1 t.2) ≤
      (1-ρ*q) * jointMass s d J (fun t => H t.1 t.2) := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))] at hf
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  exact (orderedMeasuredEventMass_mono _ (jointDonorWeight_nonneg _ _ _ hJ)
    (fun _ ht => ⟨ht.1,not_not.mpr ht.2⟩)).trans
    (orderedMeasuredEventMass_trial (A := H) (B := fun Q ω => ¬ B Q ω)
      (G := fun Q => donorConfined s d D S Q → shellOdd s d S p Q)
      (cycleMass_nonneg _ _ _ hJ) (reserveWeight_nonneg _) hq
      (fun ω => cycleMass_favorable s d hJ D S p hb _ (fun Q R => hH Q R ω))
      (fun Q _ => hf Q))

abbrev CylinderMeshEdge (w n M : ℕ) :=
  GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M

variable {w n M : ℕ}

/-- Joint event of confinement and failure of a local two-rod trial. -/
def shellMiss (D : Set (CylinderMeshEdge w n M)) (S A B : Set (CylinderVertex w n))
    (Q ω : CylinderMeshEdge w n M → Bool) : Prop :=
  donorConfined (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) D (Prod.fst ⁻¹' S) Q ∧
  ¬ shellHit S A B Q ω

/-- A free sign ratio bound with the factor of two of parity projection. -/
def ShellBias (K g ρ : ℝ) (z : CylinderVertex w n) (D : Set (CylinderMeshEdge w n M)) : Prop :=
  signedRatio (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (fun e => if e ∈ D then graphFKCoupling M (cylinderCoupling K K K) g e else 0)
    (spatialSeam (radialCut z)) ≤ 1 - 2*ρ

variable {K g ρ : ℝ} {D : Set (CylinderMeshEdge w n M)} {S A B : Set (CylinderVertex w n)}

theorem shellMiss.offRods {Q : CylinderMeshEdge w n M → Bool} {T : Finset (CylinderVertex w n)}
    (h : ∀ a ∈ T, a ∉ S) : offRods T (shellMiss D S A B Q) :=
  fun r hr t ω b => and_congr Iff.rfl (shellHit.offRods h r hr t ω b).not

theorem shellMiss.congr {Q R ω : CylinderMeshEdge w n M → Bool} (h : shellMiss D S A B Q ω)
    (he : ∀ e, (graphFKSrc cylinderSrc e).1 ∈ S ∨ (graphFKDst cylinderDst e).1 ∈ S →
      R e = Q e) : shellMiss D S A B R ω := by
  refine ⟨h.1.congr fun e he' _ => he e he',?_⟩
  rintro ⟨a,b,hc,ht⟩
  exact h.2 ⟨a,b,hc.congr (fun e hs _ => (he e (Or.inl hs)).symm),ht⟩

variable [NeZero w] [NeZero n] {z : CylinderVertex w n}

private theorem reserve_hit (hg : 0 < g) (hw : 2 ≤ w)
    (hA : ChartArm z A) (hB : ChartArm z B) (hs : ∀ a ∈ S, OuterFree z a)
    (J : CylinderEdge w n → ℝ) (Q : CylinderMeshEdge w n M → Bool)
    (H : (CylinderMeshEdge w n M → Bool) → Prop)
    (hf : ∀ T, (∀ a ∈ T, a ∈ S) → offRods T H)
    (hG : donorConfined (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      D (Prod.fst ⁻¹' S) Q → shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (Prod.fst ⁻¹' S) (spatialSeam (radialCut z)) Q) :
    Real.exp (-8*g) * orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g)) H ≤
      orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g))
        (fun ω => H ω ∧ ¬shellMiss D S A B Q ω) := by
  by_cases hc : donorConfined (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      D (Prod.fst ⁻¹' S) Q
  · obtain ⟨a,b,ht⟩ := (hG hc).contacts hw hA hB hs
    have hpair : ∀ i ∈ ({a,b} : Finset _), i ∈ S := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ht.1.1
      · exact ht.2.1.1
    exact (reserveWeight_pair hg M J a b H (hf _ hpair)).trans
      (orderedMeasuredEventMass_mono _ (reserveWeight_nonneg _)
        fun ω h => ⟨h.1,fun hn => hn.2 ⟨a,b,ht,h.2⟩⟩)
  · refine le_trans (mul_le_of_le_one_left
      (orderedMeasuredEventMass_nonneg _ (reserveWeight_nonneg _) _)
      (Real.exp_le_one_iff.mpr (by linarith only [hg]))) ?_
    exact orderedMeasuredEventMass_mono _ (reserveWeight_nonneg _)
      fun ω h => ⟨h,fun hn => hc hn.1⟩

/-- The price of missing a shell after any remote observations. -/
theorem ShellBias.trial (hb : ShellBias K g ρ z D) (hK : 0 ≤ K) (hg : 0 < g)
    (hw : 2 ≤ w) (hA : ChartArm z A) (hB : ChartArm z B) (hs : ∀ a ∈ S, OuterFree z a)
    (H : (CylinderMeshEdge w n M → Bool) → (CylinderMeshEdge w n M → Bool) → Prop)
    (hH : ∀ Q R ω, (∀ e, e ∉ D → R e = Q e) → H Q ω → H R ω)
    (hf : ∀ Q T, (∀ a ∈ T, a ∈ S) → offRods T (H Q)) :
    let J := graphFKCoupling (V := CylinderVertex w n) M
      (cylinderCoupling (w := w) (h := n) K K K) g
    jointMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) J
      (fun t => H t.1 t.2 ∧ shellMiss D S A B t.1 t.2) ≤
      (1-ρ*Real.exp (-8*g)) * jointMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        J (fun t => H t.1 t.2) :=
  jointDonorWeight_trial (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
    D (Prod.fst ⁻¹' S) (spatialSeam (radialCut z)) hb (Real.exp_pos (-8*g)).le H
    (shellMiss D S A B) hH (fun Q =>
      reserve_hit (D := D) hg hw hA hB hs (cylinderCoupling K K K) Q (H Q) (hf Q))

end TFIMCKG
