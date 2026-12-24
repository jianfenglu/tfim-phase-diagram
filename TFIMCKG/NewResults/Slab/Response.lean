module

public import TFIMCKG.NewResults.Slab.Cycle
public import TFIMCKG.NewResults.Queries.Corners

/-!
# Differentiating the variable spatial rates on the time circle

Both marked times may be arbitrary. The derivative is the sum of
bond covariances, each charged exactly one step of physical time.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M : ℕ} {b : Boundary}

/-- The bond covariance at a specified time, on the full time cycle. -/
def slabCycleResponse (g : ℝ) (u : Fin (M+1) → ℝ) (x y : FKTrotterVertex L M)
    (e : ↥(bonds L b)) (t : Fin (M+1)) : ℝ :=
  disorderedLawCov (disorderedSpinNormalized (fkSpinWeight (fkTrotterSrc (b := b))
    fkTrotterDst (slabCycleCoupling g u)))
    (fun s => spin (s x) * spin (s y))
    (fun s => spin (s ((fkSpatialEdgePair e).1,t)) * spin (s ((fkSpatialEdgePair e).2,t)))

private def slabCycleIncrement (b : Boundary) (v : Fin (M+1) → ℝ)
    (s : SpinConfig (FKTrotterVertex L M)) : ℝ :=
  ∑ p : ↥(bonds L b) × Fin (M+1), v p.2 / ((M+1 : ℕ) : ℝ) *
    (spin (s ((fkSpatialEdgePair p.1).1,p.2)) * spin (s ((fkSpatialEdgePair p.1).2,p.2)))

private theorem slabCycle_weight (b : Boundary) (g : ℝ) (u v : Fin (M+1) → ℝ)
    (r : ℝ) (s : SpinConfig (FKTrotterVertex L M)) :
    fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst
      (slabCycleCoupling g (fun t => u t + r * v t)) s =
    fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (slabCycleCoupling g u) s *
      Real.exp (r * slabCycleIncrement b v s) := by
  rw [fkSpinWeight, fkSpinWeight, Fintype.prod_sum_type, Fintype.prod_sum_type,
    slabCycleIncrement, Finset.mul_sum, Real.exp_sum, mul_right_comm,
    ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) rfl
  rintro ⟨e,t⟩ _
  rw [← Real.exp_add]
  apply congrArg Real.exp
  simp only [slabCycleCoupling, fkTrotterSrc, fkTrotterDst]
  ring

private theorem slabCycle_law (b : Boundary) (g : ℝ) (u v : Fin (M+1) → ℝ) (r : ℝ) :
    disorderedSpinNormalized (fkSpinWeight (fkTrotterSrc (L := L) (b := b)) fkTrotterDst
      (slabCycleCoupling g (fun t => u t + r * v t))) =
    tiltedLaw (fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (slabCycleCoupling g u))
      (fun _ => 0) (slabCycleIncrement b v) 0 r := by
  funext s
  simp only [disorderedSpinNormalized, tiltedLaw_apply, tiltedPartition_eq_sum,
    tiltedWeight, zero_mul, zero_add, slabCycle_weight]

theorem slabCyclePair_hasDerivAt (b : Boundary) (g : ℝ) (u v : Fin (M+1) → ℝ)
    (x y : FKTrotterVertex L M) (r : ℝ) :
    HasDerivAt (fun a => slabCyclePair b g (fun t => u t + a * v t) x y)
      (∑ e : ↥(bonds L b), ∑ t, v t / ((M+1 : ℕ) : ℝ) *
        slabCycleResponse g (fun s => u s + r * v s) x y e t) r := by
  let w := fkSpinWeight (fkTrotterSrc (L := L) (b := b)) fkTrotterDst (slabCycleCoupling g u)
  have hw (s) : 0 < w s := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hd := disorderedLawMean_tiltedLaw_hasDerivAt_right (fun _ => 0)
    (slabCycleIncrement b v) (fun s => spin (s x) * spin (s y))
    (fun s => (hw s).le) ⟨(fun _ => false),hw _⟩ 0 r
  have hl (a : ℝ) : slabCyclePair b g (fun t => u t + a * v t) x y =
      disorderedLawMean (tiltedLaw w (fun _ => 0) (slabCycleIncrement b v) 0 a)
        (fun s => spin (s x) * spin (s y)) := by
    unfold slabCyclePair disorderedIsingZeroTwoPoint disorderedIsingMean
    have he : disorderedIsingWeight (fkTrotterSrc (L := L) (b := b)) fkTrotterDst
        (slabCycleCoupling g (fun t => u t + a * v t)) (fun _ => 0) =
        fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst
          (slabCycleCoupling g (fun t => u t + a * v t)) := by
      funext s
      simp [disorderedIsingWeight]
    rw [he, slabCycle_law]
  simp only [hl, slabCycleResponse, slabCycle_law]
  unfold slabCycleIncrement at hd
  rw [disorderedLawCov_linear, Fintype.sum_prod_type] at hd
  exact hd

/-- Compare the total response of a single spatial bond with its
response on any half of the time circle. Only periods divisible by
eight will be needed. The bound is uniform before the volume and mesh. -/
def SlabResponseBound (K g : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (L M r : ℕ), 0 < r → M+1 = 8*r → ∀ (b : Boundary)
    (u : Fin (M+1) → ℝ), (∀ t, u t ∈ Set.Icc (K/2) K) →
    ∀ (T : Finset (Fin (M+1))), 4*r ≤ T.card →
    ∀ (x y : FKTrotterVertex L M) (e : ↥(bonds L b)),
      ∑ t, slabCycleResponse g u x y e t ≤ D * ∑ t ∈ T, slabCycleResponse g u x y e t

private theorem slabCycle_increment_nonneg {D : ℝ} {T : Finset (Fin (M+1))}
    (F : Fin (M+1) → ℝ) (h : ∑ t, F t ≤ D * ∑ t ∈ T, F t) :
    0 ≤ ∑ t, ((if t ∈ T then D else 0) - 1) / ((M+1 : ℕ) : ℝ) * F t := by
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, one_mul, ite_mul,
    zero_mul, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

/-- Shift part of the spatial rate into the unused half, while keeping
all time bonds. Monotonicity follows along the entire segment. -/
theorem SlabResponseBound.donor {K g : ℝ} (hb : SlabResponseBound K g)
    (hK : 0 < K) (hg : 0 < g) :
    ∃ k : ℝ, 0 < k ∧ k < K ∧ ∀ (L M r : ℕ), 0 < r → M+1 = 8*r →
    ∀ (hn : 4*r ≤ M) (b : Boundary) (S : Finset (Site L))
      (x y : FKTrotterVertex L (4*r)),
    slabTwoPoint b S (4*r) K g ((↑(M+1 : ℕ) : ℝ)⁻¹) x y ≤
      slabCyclePair b g (fun _ => k) (slabCycleSite hn x) (slabCycleSite hn y) := by
  obtain ⟨D,hD,H⟩ := hb
  let δ := K / (2 * (D+1))
  have hp : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * (D+1)) = K := div_mul_cancel₀ K (by positivity)
  have hδ : δ ≤ K/2 := by nlinarith only [he, mul_pos hp hD]
  refine ⟨K-δ,by linarith,sub_lt_self _ hp,?_⟩
  intro L M r hr hM hn b S x y
  let T := (slabCore hn)ᶜ
  have hT : 4*r ≤ T.card := by
    rw [show T = (slabCore hn)ᶜ from rfl, Finset.card_compl, card_slabCore, Fintype.card_fin]
    omega
  let u (t : Fin (M+1)) := K - δ * (if t ∈ T then D else 0)
  let v (t : Fin (M+1)) := (if t ∈ T then D else 0) - 1
  have hu (a : ℝ) (ha : a ∈ Set.Icc 0 δ) (t) : u t + a * v t ∈ Set.Icc (K/2) K := by
    dsimp only [u,v]
    have hd := mul_nonneg (sub_nonneg.mpr ha.2) hD.le
    split
    · constructor <;> nlinarith only [he, ha.1, ha.2, hd, mul_nonneg ha.1 hD.le]
    · constructor <;> nlinarith only [ha.1,ha.2,hδ]
  have hu₀ (t) : 0 ≤ u t := by
    have h := (hu 0 (Set.left_mem_Icc.mpr hp.le) t).1
    simpa using (le_trans (half_pos hK).le h)
  have huK (t) (ht : t ∈ slabCore hn) : u t = K := by
    simp [u,T,ht]
  refine (slabTwoPoint_le_cycle hn hg hu₀ huK b S x y).trans ?_
  let z := slabCycleSite hn x
  let w := slabCycleSite hn y
  have hd := slabCyclePair_hasDerivAt b g u v z w
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) δ)
    (fun a _ => (hd a).continuousAt.continuousWithinAt)
    (fun a _ => (hd a).hasDerivWithinAt) (by
      intro a ha
      exact Finset.sum_nonneg fun e _ => slabCycle_increment_nonneg _
        (H L M r hr hM b _ (hu a (interior_subset ha)) T hT z w e))
  have hk : (fun t => u t + δ * v t) = fun _ => K - δ := by
    funext t
    dsimp only [u,v]
    ring
  have h := hm (Set.left_mem_Icc.mpr hp.le) (Set.right_mem_Icc.mpr hp.le) hp.le
  simpa only [zero_mul, add_zero, hk] using h

end TFIMCKG
