module
public import TFIMCKG.CriticalSimonLiebShell

/-! Exact susceptibility summation after the pointwise finite Simon–Lieb
inequality. The outer response is normalized in the time coordinate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

/-- Summing the actual pointwise structure costs at most the number of
interior sites. An outer column sum independent of its marked vertex
is precisely the susceptibility entering the recursion. -/
theorem simon_exit_sum_of_pointwise
    {Y E : Type*} [Fintype Y] [Fintype E]
    (inside : Finset Y) (f : Y → ℝ) (w : E → ℝ) (G : E → Y → ℝ)
    (hf : ∀ y, f y ≤ 1) (hw : ∀ e, 0 ≤ w e) (hG : ∀ e y, 0 ≤ G e y)
    (hSL : ∀ y, y ∉ inside → f y ≤ ∑ e, w e * G e y)
    (htrans : ∀ e, ∑ y, G e y = ∑ y, f y) :
    ∑ y, f y ≤ (inside.card : ℝ) + (∑ e, w e) * ∑ y, f y := by
  calc
    _ ≤ ∑ y, ((if y ∈ inside then (1 : ℝ) else 0) + ∑ e, w e * G e y) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : y ∈ inside
      · rw [ite_eq_left hy]
        exact (hf y).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hG e y)))
      · simpa only [ite_eq_right hy,zero_add] using hSL y hy
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        simp
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,htrans]
        rw [Finset.sum_mul]

/-- Time averaging the exterior target can be done before the spatial
summation; the pointwise inequalities need only hold off the inner square. -/
theorem simon_exit_sum_of_time_pointwise {Y E : Type*} [Fintype Y] [Fintype E]
    (n : ℕ) (inside : Finset Y) (f : Y → Fin (n+1) → ℝ)
    (w : E → ℝ) (G : E → Y → Fin (n+1) → ℝ)
    (hf : ∀ y t, f y t ≤ 1) (hw : ∀ e, 0 ≤ w e) (hG : ∀ e y t, 0 ≤ G e y t)
    (hSL : ∀ y, y ∉ inside → ∀ t, f y t ≤ ∑ e, w e * G e y t)
    (htrans : ∀ e, ∑ y, ((n:ℝ)+1)⁻¹ * ∑ t, G e y t =
      ∑ y, ((n:ℝ)+1)⁻¹ * ∑ t, f y t) :
    ∑ y, ((n:ℝ)+1)⁻¹ * ∑ t, f y t ≤
      (inside.card : ℝ) + (∑ e, w e) * ∑ y, ((n:ℝ)+1)⁻¹ * ∑ t, f y t := by
  refine simon_exit_sum_of_pointwise inside _ w _ ?_ hw ?_ ?_ htrans
  · intro y
    calc
      _ ≤ ((n:ℝ)+1)⁻¹ * ∑ _t : Fin (n+1), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hf y t) (by positivity)
      _ = 1 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one,mul_one]
        field_simp
  · intro e y
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun t _ => hG e y t
  · intro y hy
    calc
      _ ≤ ((n:ℝ)+1)⁻¹ * ∑ t, ∑ e, w e * G e y t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hSL y hy t) (by positivity)
      _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.mul_sum]
        ring

def criticalMeshFullPair (L n : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (s t : Fin (n+1)) : ℝ :=
  fkConnectionProb (fkTrotterSrc (M := n) (b := b)) fkTrotterDst
    (fkTrotterCoupling K g) (x,s) (y,t)

theorem criticalMeshFullPair_mem_unit (L n : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (s t : Fin (n+1)) :
    criticalMeshFullPair L n b K g x y s t ∈ Set.Icc (0:ℝ) 1 := by
  let src := fkTrotterSrc (L := L) (M := n) (b := b)
  let dst := fkTrotterDst (L := L) (M := n) (b := b)
  let J : FKTrotterEdge L n b → ℝ := fkTrotterCoupling K g
  let F (a : FKTrotterEdge L n b → Bool) : ℝ :=
    if fkIntrinsicConnected src dst a (x,s) (y,t) then 1 else 0
  have hw := fkFreeBondMarginal_nonneg src dst J (fkTrotterCoupling_nonneg hK hg)
  have hZ := fkFreePartition_pos src dst J (fkTrotterCoupling_nonneg hK hg)
  change fkFreeAverage src dst J F ∈ _
  unfold fkFreeAverage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hw a) (by dsimp [F]; split <;> norm_num)) hZ.le
  · apply (div_le_one hZ).mpr
    unfold fkFreePartition
    exact Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (hw a) (by dsimp [F]; split <;> norm_num)

theorem criticalMesh_simonLieb_recursion {r L : ℕ} (n : ℕ) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (inside : Finset (Site L))
    (hcard : inside.card = (2*r+1)^2)
    (x : Site L) (outer : CriticalSquareExit r → Site L)
    (hSL : ∀ y, y ∉ inside → ∀ t : Fin (n+1),
      fkCriticalMeshCorrelation L n .periodic K g x y t ≤
        ∑ p : CriticalSquareExit r × Fin (n+1),
          (Real.tanh (K/((n:ℝ)+1)) *
            fkCriticalMeshCorrelation (2*r+1) n .free K g (criticalBoxCenter r)
              (criticalExitInner r p.1) p.2) *
          criticalMeshFullPair L n .periodic K g (outer p.1) y p.2 t)
    (htrans : ∀ p : CriticalSquareExit r × Fin (n+1),
      ∑ y : Site L, ((n:ℝ)+1)⁻¹ *
        ∑ t : Fin (n+1), criticalMeshFullPair L n .periodic K g (outer p.1) y p.2 t =
        criticalMeshSusceptibility L n .periodic K g x) :
    criticalMeshSusceptibility L n .periodic K g x ≤
      ((2*r+1 : ℕ) : ℝ)^2 +
        criticalMeshExitCoeff r n K g * criticalMeshSusceptibility L n .periodic K g x := by
  have htanh : 0 ≤ Real.tanh (K/((n:ℝ)+1)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hK (by positivity))) (Real.cosh_pos _).le
  let w (p : CriticalSquareExit r × Fin (n+1)) :=
    Real.tanh (K/((n:ℝ)+1)) *
      fkCriticalMeshCorrelation (2*r+1) n .free K g (criticalBoxCenter r)
        (criticalExitInner r p.1) p.2
  have hsum := simon_exit_sum_of_time_pointwise n inside
    (fkCriticalMeshCorrelation L n .periodic K g x) w
    (fun p y t => criticalMeshFullPair L n .periodic K g (outer p.1) y p.2 t)
    (fun y t => (fkCriticalMeshCorrelation_mem_unit L n .periodic K g hK hg x y t).2)
    (fun p => mul_nonneg htanh (fkCriticalMeshCorrelation_mem_unit (2*r+1) n .free K g
      hK hg (criticalBoxCenter r) (criticalExitInner r p.1) p.2).1)
    (fun p y t => (criticalMeshFullPair_mem_unit L n .periodic K g hK hg _ y p.2 t).1)
    hSL htrans
  change criticalMeshSusceptibility _ _ _ _ _ _ ≤ _ +
    (∑ p, w p) * criticalMeshSusceptibility _ _ _ _ _ _ at hsum
  have hw : (∑ p, w p) = criticalMeshExitCoeff r n K g := by
    simp only [w,criticalMeshExitCoeff,criticalMeshMean,Fintype.sum_prod_type,←Finset.mul_sum]
    field_simp
  rw [hw,hcard,Nat.cast_pow] at hsum
  exact hsum

end TFIMCKG
