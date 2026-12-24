module
public import TFIMCKG.CriticalDSSBoundary

/-! Exact finite Ising disintegration across a spatial boundary.
The two bulk edge sets and the crossing bonds are retained, including
multiplicities. Exterior ghost edges can be part of the outer graph. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V U E G I : Type*} [Fintype V] [Fintype U] [Fintype E] [Fintype G] [Fintype I]

def fkSplitBoundarySrc (s : E → V) (p : G → U) (x : I → V) : (E ⊕ G) ⊕ I → V ⊕ U :=
  Sum.elim (Sum.elim (Sum.inl ∘ s) (Sum.inr ∘ p)) (Sum.inl ∘ x)

def fkSplitBoundaryDst (d : E → V) (q : G → U) (y : I → U) : (E ⊕ G) ⊕ I → V ⊕ U :=
  Sum.elim (Sum.elim (Sum.inl ∘ d) (Sum.inr ∘ q)) (Sum.inr ∘ y)

omit [Fintype U] in
/-- Exact product of the inner spin weight, outer spin weight and signed
longitudinal boundary-field contribution. -/
theorem fkSplitBoundaryWeight_eq
    (s d : E → V) (J : E → ℝ) (p q : G → U) (A : G → ℝ)
    (x : I → V) (y : I → U) (K : I → ℝ)
    (a : V → Bool) (b : U → Bool) :
    fkSpinWeight (fkSplitBoundarySrc s p x) (fkSplitBoundaryDst d q y)
        (Sum.elim (Sum.elim J A) K) (Sum.elim a b) =
      fkSpinWeight s d J a * fkSpinWeight p q A b *
        Real.exp (∑ v : V, fkFieldOfBoundaryBonds x K (b ∘ y) v * spin (a v)) := by
  unfold fkSpinWeight
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  unfold fkFieldOfBoundaryBonds
  simp only [Finset.sum_apply, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [fkSplitBoundarySrc, fkSplitBoundaryDst, fkSingleSiteField, ite_mul, mul_right_comm]

private theorem fkInnerBoundaryPartition_pos (s d : E → V) (J : E → ℝ)
    (fields : V → ℝ) :
    0 < ∑ a : V → Bool, fkSpinWeight s d J a *
      Real.exp (∑ v : V, fields v * spin (a v)) := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro a _
  unfold fkSpinWeight
  exact mul_pos (Finset.prod_pos fun e _ => Real.exp_pos _) (Real.exp_pos _)

/-- Exact replacement of the interior spin by its physical conditional
mean inside a full-graph spin-product sum. -/
theorem fkSplitBoundary_center_replace
    (s d : E → V) (J : E → ℝ) (p q : G → U) (A : G → ℝ)
    (x : I → V) (y : I → U) (K : I → ℝ) (o : V) (F : (U → Bool) → ℝ) :
    let weight := fkSpinWeight (fkSplitBoundarySrc s p x) (fkSplitBoundaryDst d q y)
        (Sum.elim (Sum.elim J A) K)
    (∑ z : (V ⊕ U) → Bool, weight z * (spin (z (Sum.inl o)) * F (z ∘ Sum.inr))) =
      ∑ z : (V ⊕ U) → Bool, weight z *
        (fkSpinFieldMean s d J (fkFieldOfBoundaryBonds x K ((z ∘ Sum.inr) ∘ y)) o *
          F (z ∘ Sum.inr)) := by
  classical
  let e : (U → Bool) × (V → Bool) ≃ ((V ⊕ U) → Bool) :=
    ⟨fun w => Sum.elim w.2 w.1, fun z => (z ∘ Sum.inr,z ∘ Sum.inl),
      (by intro w; apply Prod.ext <;> funext v <;> rfl),
      fun z => funext fun v => by cases v <;> rfl⟩
  dsimp only
  rw [← e.sum_comp, ← e.sum_comp]
  change (∑ w : (U → Bool) × (V → Bool),
      fkSpinWeight (fkSplitBoundarySrc s p x) (fkSplitBoundaryDst d q y)
        (Sum.elim (Sum.elim J A) K) (Sum.elim w.2 w.1) * (spin (w.2 o) * F w.1)) =
    ∑ w : (U → Bool) × (V → Bool),
      fkSpinWeight (fkSplitBoundarySrc s p x) (fkSplitBoundaryDst d q y)
        (Sum.elim (Sum.elim J A) K) (Sum.elim w.2 w.1) *
      (fkSpinFieldMean s d J (fkFieldOfBoundaryBonds x K (w.1 ∘ y)) o * F w.1)
  simp_rw [fkSplitBoundaryWeight_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ a : V → Bool, (fkSpinWeight s d J a * fkSpinWeight p q A b *
       Real.exp (∑ v : V, fkFieldOfBoundaryBonds x K (b ∘ y) v * spin (a v))) *
       (spin (a o) * F b)) = _
  let H := fkFieldOfBoundaryBonds x K (b ∘ y)
  let W (a : V → Bool) := fkSpinWeight s d J a * Real.exp (∑ v : V, H v * spin (a v))
  have hZ : (∑ a, W a) ≠ 0 := (fkInnerBoundaryPartition_pos s d J H).ne'
  change (∑ a, (fkSpinWeight s d J a * fkSpinWeight p q A b *
        Real.exp (∑ v : V, H v * spin (a v))) * (spin (a o) * F b)) =
    ∑ a, (fkSpinWeight s d J a * fkSpinWeight p q A b *
        Real.exp (∑ v : V, H v * spin (a v))) * (fkSpinFieldMean s d J H o * F b)
  have hL : (∑ a, (fkSpinWeight s d J a * fkSpinWeight p q A b *
        Real.exp (∑ v : V, H v * spin (a v))) * (spin (a o) * F b)) =
      (fkSpinWeight p q A b * F b) * ∑ a, W a * spin (a o) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [W]
    ring
  have hR : (∑ a, (fkSpinWeight s d J a * fkSpinWeight p q A b *
        Real.exp (∑ v : V, H v * spin (a v))) * (fkSpinFieldMean s d J H o * F b)) =
       (fkSpinWeight p q A b * F b) * (fkSpinFieldMean s d J H o * ∑ a, W a) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [W]
    ring
  rw [hL,hR]
  change _ = (fkSpinWeight p q A b * F b) * (((∑ a, W a*spin (a o)) / ∑ a, W a) * ∑ a, W a)
  rw [div_mul_cancel₀ _ hZ]

/-- The physical finite comparison: actual connectivity of the ghost to
the inner center is bounded by the sum of products of free inner
connectivities and full exterior-ghost connectivities. -/
theorem fkSplitBoundary_DSS_exit
    (s d : E → V) (J : E → ℝ) (p q : G → U) (A : G → ℝ)
    (x : I → V) (y : I → U) (K : I → ℝ) (o : V) (gh : U)
    (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, 0 ≤ A e) (hK : ∀ e, 0 ≤ K e)
    (hDSS : ∀ (v : V) (t : ℝ) (h : V → ℝ), 0 ≤ t →
      fkSpinFieldMean s d J (h + fkSingleSiteField v t) o -
        fkSpinFieldMean s d J (h - fkSingleSiteField v t) o ≤
      fkSpinFieldMean s d J (fkSingleSiteField v t) o -
        fkSpinFieldMean s d J (fkSingleSiteField v (-t)) o) :
    let src := fkSplitBoundarySrc s p x
    let dst := fkSplitBoundaryDst d q y
    let w := Sum.elim (Sum.elim J A) K
    fkFreeAverage src dst w (fun ω =>
        if fkIntrinsicConnected src dst ω (Sum.inr gh) (Sum.inl o) then 1 else 0) ≤
      ∑ i : I, Real.tanh (K i) *
        fkFreeAverage s d J (fun ω =>
          if fkIntrinsicConnected s d ω o (x i) then 1 else 0) *
        fkFreeAverage src dst w (fun ω =>
          if fkIntrinsicConnected src dst ω (Sum.inr gh) (Sum.inr (y i)) then 1 else 0) := by
  let src := fkSplitBoundarySrc s p x
  let dst := fkSplitBoundaryDst d q y
  let w := Sum.elim (Sum.elim J A) K
  have hw : ∀ e, 0 ≤ w e := by
    intro e
    rcases e with (e|e)
    · rcases e with (e|e)
      · exact hJ e
      · exact hA e
    · exact hK e
  have h := fkDSS_ghost_boundary s d J o src dst w hw (Sum.inr gh) x
    (Sum.inr ∘ y) K hDSS hK
  let F (a : U → Bool) := spin (a gh)
  let O (a : (V ⊕ U) → Bool) : ℝ := spin (a (Sum.inr gh)) * spin (a (Sum.inl o))
  let D (a : (V ⊕ U) → Bool) : ℝ := spin (a (Sum.inr gh)) *
    fkSpinFieldMean s d J (fkFieldOfBoundaryBonds x K (a ∘ (Sum.inr ∘ y))) o
  have he : fkJointSpinAverage src dst w D = fkJointSpinAverage src dst w O := by
    unfold fkJointSpinAverage
    rw [← fkSpinExpectation_eq_joint, ← fkSpinExpectation_eq_joint]
    congr 1
    have hsplit := fkSplitBoundary_center_replace s d J p q A x y K o F
    dsimp only at hsplit
    calc
      _ = ∑ z, fkSpinWeight src dst w z *
          (fkSpinFieldMean s d J (fkFieldOfBoundaryBonds x K ((z ∘ Sum.inr) ∘ y)) o *
            F (z ∘ Sum.inr)) := by
        apply Finset.sum_congr (by ext z; simp)
        intro z _
        dsimp [D,F]
        simp only [Function.comp_assoc]
        ring
      _ = ∑ z, fkSpinWeight src dst w z * (spin (z (Sum.inl o)) * F (z ∘ Sum.inr)) :=
        hsplit.symm
      _ = _ := by
        apply Finset.sum_congr (by ext z; simp)
        intro z _
        dsimp [O,F]
        ring
  change 2 * fkJointSpinAverage src dst w D ≤ _ at h
  rw [he] at h
  unfold fkJointSpinAverage at h
  rw [← fkSpinExpectation_eq_joint] at h
  dsimp only [O] at h
  rw [fkFreeSpin_twoPoint_eq_connection] at h
  simp_rw [mul_assoc (2:ℝ), ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end TFIMCKG
