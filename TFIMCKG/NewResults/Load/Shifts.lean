module

public import TFIMCKG.NewResults.Load.Bound

/-!
# Exceptional fractions for uniform shifts

Appendix J.2.4, L4908–4914. First prove the bound on the joint mass
with an independent uniform shift. Markov's inequality controls the
fraction of exceptional shifts for a given pair of skeletons.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {X Z : Type} [Fintype X] [Fintype Z]

def exceptionFraction (A : Z → X → Prop) (x : X) : ℝ :=
  ((Finset.univ.filter fun z => A z x).card : ℝ) / Fintype.card Z

theorem exceptionFraction_mean (μ : X → ℝ) (A : Z → X → Prop) :
    ∑ x, μ x * exceptionFraction A x =
      (∑ z, orderedMeasuredEventMass μ (A z)) / Fintype.card Z := by
  have he (x) : μ x * exceptionFraction A x =
      (∑ z, if A z x then μ x else 0) / Fintype.card Z := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,
      exceptionFraction,div_mul_eq_mul_div]
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_comm]
  rfl

theorem exceptionFraction_bound [Nonempty Z] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (A : Z → X → Prop) {B : ℝ} (ht : ∀ z, orderedMeasuredEventMass μ (A z) ≤ Real.exp B) :
    (∑ x, μ x * exceptionFraction A x) ≤ Real.exp B ∧
    orderedMeasuredEventMass μ (fun x => Real.exp (B/2) < exceptionFraction A x) ≤
      Real.exp (B/2) := by
  have hm : (∑ x, μ x * exceptionFraction A x) ≤ Real.exp B := by
    rw [exceptionFraction_mean,div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Z))]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun z _ => ht z)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm]
  refine ⟨hm,(mul_le_mul_iff_left₀ (Real.exp_pos (B/2))).mp ?_⟩
  rw [← Real.exp_add,add_halves]
  refine le_trans ?_ hm
  rw [orderedMeasuredEventMass,Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  next h => exact mul_le_mul_of_nonneg_left h.le (hμ x)
  rw [zero_mul]
  exact mul_nonneg (hμ x) (by unfold exceptionFraction; positivity)

variable {w h M : ℕ}

/-- The Boolean value true selects reflection before translation. -/
def shiftRod [NeZero w] (z : Bool × Fin w) : Equiv.Perm (CylinderVertex w h) :=
  if z.1 then
    ⟨fun x => (z.2 - x.1,x.2),fun x => (z.2 - x.1,x.2),
      fun _ => by simp,fun _ => by simp⟩
  else
    ⟨fun x => (x.1 + z.2,x.2),fun x => (x.1 - z.2,x.2),
      fun _ => by simp,fun _ => by simp⟩

theorem shiftRod_apply [NeZero w] (z : Bool × Fin w) (x : CylinderVertex w h) :
    shiftRod z x = (if z.1 then -x.1 + z.2 else x.1 + z.2, x.2) := by
  cases hz : z.1 <;> simp [shiftRod,hz,sub_eq_add_neg,add_comm]

def shiftLoadException [NeZero w] (Δ : ℝ)
    (select : Bool × Fin w → SkeletonPair w h M → Finset (CylinderVertex w h))
    (z : Bool × Fin w) (t : SkeletonPair w h M) : Prop :=
  ∃ u : SkeletonPair w h M, u.1.card + u.2.card ≤ 4 ∧ containsTuple u.1 u.2 t ∧
    ∃ x ∈ select z u,
      Δ < (rodVisitors x t.1 + rodVisitors ((shiftRod z).symm x) t.2 : ℕ)

theorem shiftLoadException_eq [NeZero w] (Δ : ℝ)
    (select : Bool × Fin w → SkeletonPair w h M → Finset (CylinderVertex w h))
    (z : Bool × Fin w) :
    shiftLoadException Δ select z = tupleException
      (fun u => (select z u).image fun x => (x,(shiftRod z).symm x))
      (rodOverload Δ) := by
  funext t
  apply propext
  constructor
  · rintro ⟨u,hu,ht,x,hx,hb⟩
    exact ⟨u,hu,ht,_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hb⟩
  · rintro ⟨u,hu,ht,y,hy,hb⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨u,hu,ht,x,hx,hb⟩

theorem critical_shift_load_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    let K := tfimThermalCriticalCoupling g
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 5 ≤ h → ∀ᶠ M : ℕ in atTop,
      let w := h*k
      letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
      let μ := transverseSkeleton K g M w h
      ∀ [NeZero w] (select : Bool × Fin w → SkeletonPair w h M → Finset (CylinderVertex w h)),
        (∀ z u, (select z u).card ≤ N) →
        let A := shiftLoadException (C*k / Real.log k) select
        (∑ t, iidMass μ t * exceptionFraction A t) ≤ Real.exp (-c*k) ∧
          orderedMeasuredEventMass (iidMass μ)
            (fun t => Real.exp (-c*k/2) < exceptionFraction A t) ≤ Real.exp (-c*k/2) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C,hC,ht⟩ := critical_tuple_load_of_inputs hBG g hg N hc
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with k hk h hh
  filter_upwards [hk h hh] with M hm w μ hw select hN A
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  have h₀ := (transverseSkeleton_probability hK hg M w h).1
  refine exceptionFraction_bound (iidMass μ) (fun t => mul_nonneg (h₀ _) (h₀ _)) A ?_
  intro z
  rw [show A z = _ from shiftLoadException_eq _ select z]
  exact hm _ (fun u => Finset.card_image_le.trans (hN z u))

end TFIMCKG
