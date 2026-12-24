module

public import TFIMCKG.OrderedSquareColumns

/-! Measured observables at arbitrary times in the column-pinned Trotter law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology BigOperators Matrix Matrix.Norms.Operator Classical

private def rotateMeshPaths {I : Type*} {M : ℕ} (t : Fin (M+1)) :
    (Fin (M+1) → I) ≃ (Fin (M+1) → I) where
  toFun r u := r (u+t)
  invFun r u := r (u-t)
  left_inv r := by funext u; simp
  right_inv r := by funext u; simp

private theorem cyclic_weight_rotate {I : Type*} (T : Matrix I I ℂ) (M : ℕ)
    (t : Fin (M+1)) (r : Fin (M+1) → I) :
    (∏ u, T ((rotateMeshPaths t r) u) ((rotateMeshPaths t r) (u+1))) =
      ∏ u, T (r u) (r (u+1)) := by
  apply Fintype.prod_equiv (Equiv.addRight t)
  intro i
  change T (r (i+t)) (r (i+1+t)) = T (r (i+t)) (r (i+t+1))
  rw [add_right_comm]

/-- All finite periodic times have exactly the same single-slice insertion,
also on a compressed state space. The equality does not require commuting
the insertion through the transfer matrix. -/
theorem matrix_weighted_cyclic_sum_at_time {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (F : I → ℝ) (M : ℕ) (t : Fin (M+1)) :
    ∑ r : Fin (M+1) → I, F (r t) * (∏ u, A (r u) (r (u+1))).re =
      ∑ z : I, F z * ((A^(M+1)) z z).re := by
  classical
  calc
    _ = ∑ r : Fin (M+1) → I, F (r 0) * (∏ u, A (r u) (r (u+1))).re := by
      apply Fintype.sum_equiv (rotateMeshPaths t)
      intro r
      rw [cyclic_weight_rotate]
      simp [rotateMeshPaths]
    _ = _ := by
      simp only [matrix_pow_diag_eq_cyclic_sum, Complex.re_sum, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      symm
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M+1) => I))
      intro p
      simp [Fin.consEquiv]

/-- Sums over all compatible column-pinned trajectories can be taken
directly on full spin configurations by inserting the true pin constraint. -/
private theorem fkPinned_trajectory_sum (L M : ℕ) (lo hi : Finset (Site L)) (v : Bool)
    (W : (FKTrotterVertex L M → Bool) → ℝ) :
    (∑ r : Fin (M+1) → FKPinnedConfig lo hi v,
      W (fkTrotterTrajectoryEquiv L M (fun t => (r t).1))) =
    ∑ s : FKTrotterVertex L M → Bool,
      if fkPins (fkPinColumns M lo) (fkPinColumns M hi) v s then W s else 0 := by
  classical
  let phase := fun r : Fin (M+1) → SpinConfig (Site L) => ∀ t, fkPins lo hi v (r t)
  let e : {r // phase r} ≃ (Fin (M+1) → FKPinnedConfig lo hi v) := Equiv.subtypePiEquivPi
  let τ := fkTrotterTrajectoryEquiv L M
  calc
    _ = ∑ r : {r // phase r}, W (τ r.1) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ r ∈ Finset.univ.filter phase, W (τ r) :=
      (Finset.sum_subtype (Finset.univ.filter phase) (fun r => by simp) (fun r => W (τ r))).symm
    _ = ∑ r : Fin (M+1) → SpinConfig (Site L),
        (if fkPins (fkPinColumns M lo) (fkPinColumns M hi) v (τ r) then W (τ r) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro r _
      by_cases hr : phase r <;> simp [τ,phase,fkPins_columns_iff] at hr ⊢
    _ = _ := by apply Fintype.sum_equiv τ; intro; rfl

/-- The finite pinned normalized expectation of an arbitrary observable
on a chosen time slice is the normalized weighted diagonal of the
restricted matrix power. The pins remain in force at *all* times. -/
theorem fkPinMeshExpectation_eq_transfer (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g)
    (lo hi : Finset (Site L)) (v : Bool) (F : SpinConfig (Site L) → ℝ) (t : Fin (M+1)) :
    let e : FKPinnedConfig lo hi v → SpinConfig (Site L) := Subtype.val
    let A := (tfimTrotterTransfer L M b K g).submatrix e e
    fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo) (fkPinColumns M hi)
      (fkTrotterCoupling (b := b) K g) v (fun s => F (fun x => s (x,t))) =
      (∑ z : FKPinnedConfig lo hi v, F z.val * ((A^(M+1)) z z).re) / (A^(M+1)).trace.re := by
  classical
  dsimp only
  let T := tfimTrotterTransfer L M b K g
  let A : Matrix (FKPinnedConfig lo hi v) (FKPinnedConfig lo hi v) ℂ := T.submatrix Subtype.val Subtype.val
  let C := tfimTrotterLinkConstant L M g ^ (M+1)
  let W := fun s : FKTrotterVertex L M → Bool => F (fun x => s (x,t)) * fkTrotterSpinWeight L M b K g s
  have hN : (∑ z : FKPinnedConfig lo hi v, F z.1*((A^(M+1)) z z).re) =
      C * ∑ s : FKTrotterVertex L M → Bool,
        if fkPins (fkPinColumns M lo) (fkPinColumns M hi) v s then W s else 0 := by
    rw [← matrix_weighted_cyclic_sum_at_time A (fun z => F z.1) M t, ← fkPinned_trajectory_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have he := congrArg Complex.re
      (tfimTrotterTraceProduct_eq_spinWeight L M b K g hg (fun t => (r t).1))
    change (∏ u, A (r u) (r (u+1))).re =
      C * fkTrotterSpinWeight L M b K g (fkTrotterTrajectoryEquiv L M (fun t => (r t).1)) at he
    rw [he]
    dsimp [W, fkTrotterTrajectoryEquiv]
    ring
  change _ = (∑ z : FKPinnedConfig lo hi v, F z.val * ((A^(M+1)) z z).re) / _
  rw [hN,tfimPinnedTrotter_trace_eq_spinPartition L M b K g hg lo hi v]
  have hc : C ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')
  rw [mul_div_mul_left _ _ hc]
  unfold fkPinnedExpectation
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro s _
  by_cases h : fkPins (fkPinColumns M lo) (fkPinColumns M hi) v s <;>
    simp [h,W,fkTrotterSpinWeight]

/-- The normalized Born expectation of the exact quantum Gibbs state of
the compressed Hamiltonian, for a diagonal physical observable F. -/
def tfimPinnedQuantumMean (L : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L))
    (v : Bool) (F : SpinConfig (Site L) → ℝ) : ℝ :=
  let e := Function.Embedding.subtype (fkPins lo hi v)
  (∑ z : FKPinnedConfig lo hi v,
    F z.val * (gibbsWeight (tfimPinnedHamiltonian L b K g e) z z).re) /
    tfimPinnedPartition L b K g lo hi v

/-- With genuine column pins, the Born limit is the same for any choice
of the measured time t_M, even when the time depends on the mesh size. -/
theorem fkPinMeshExpectation_tendsto_quantumMean (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool)
    (F : SpinConfig (Site L) → ℝ) (t : (M : ℕ) → Fin (M+1)) :
    Tendsto (fun M : ℕ => fkPinnedExpectation fkTrotterSrc fkTrotterDst
      (fkPinColumns M lo) (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) v
      (fun s => F (fun x => s (x,t M)))) atTop (𝓝 (tfimPinnedQuantumMean L b K g lo hi v F)) := by
  classical
  let _ : Nonempty (FKPinnedConfig lo hi v) := ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩
  let e := Function.Embedding.subtype (fkPins lo hi v)
  have hw := tfimPinnedTrotter_tendsto L b K g e
  let num := fun A : Matrix (FKPinnedConfig lo hi v) (FKPinnedConfig lo hi v) ℂ =>
    ∑ z : FKPinnedConfig lo hi v, F z.val * (A z z).re
  have hn : Continuous num := by
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_apply_apply z z))
  have hd' : Continuous (fun A : Matrix (FKPinnedConfig lo hi v) (FKPinnedConfig lo hi v) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  simp_rw [fkPinMeshExpectation_eq_transfer L _ b K g hg lo hi v F]
  exact (hn.continuousAt.tendsto.comp hw).div (hd'.continuousAt.tendsto.comp hw)
    (tfimPinnedPartition_pos L b K g lo hi hd v).ne'

/-- Average of these normalized expectations equals the expectation of the
average, with no hidden renormalization when conditioning on the pins. -/
private theorem fkPinnedExpectation_average {V E T : Type*} [Fintype V] [Fintype E]
    [Fintype T] (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) (v : Bool)
    (F : T → (V → Bool) → ℝ) (n : ℝ) :
    fkPinnedExpectation src dst lo hi J v (fun s => (∑ t, F t s)/n) =
    (∑ t, fkPinnedExpectation src dst lo hi J v (F t)) / n := by
  classical
  unfold fkPinnedExpectation
  rw [← Finset.sum_div, div_right_comm, Finset.sum_comm]
  congr 1
  conv_rhs => rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : fkPins lo hi v s
  · simp only [ite_eq_left hs, Finset.sum_mul, div_mul_eq_mul_div]
  · simp [hs]

theorem fkPinMeshMean_eq_singleSlice (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g)
    (lo hi : Finset (Site L)) (v : Bool) :
    fkPinMeshMean L M b K g lo hi v =
      fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo) (fkPinColumns M hi)
        (fkTrotterCoupling (b := b) K g) v (fun s => bondSum b (fun x => s (x,0))) := by
  unfold fkPinMeshMean
  rw [fkPinnedExpectation_average]
  simp_rw [fkPinMeshExpectation_eq_transfer L M b K g hg lo hi v (bondSum b)]
  simp [nsmul_eq_mul, (show (M:ℝ)+1 ≠ 0 by positivity), mul_div_cancel_left₀]

/-- The finite-mesh normalized directional energy converges to the *actual*
quantum thermal bond expectation at each spatial coupling. -/
theorem fkPinMeshMean_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool) :
    Tendsto (fun M => fkPinMeshMean L M b K g lo hi v) atTop
      (𝓝 (tfimPinnedQuantumMean L b K g lo hi v (bondSum b))) := by
  simp_rw [fkPinMeshMean_eq_singleSlice L _ b K g hg lo hi v]
  exact fkPinMeshExpectation_tendsto_quantumMean L b K g hg lo hi hd v (bondSum b) (fun _ => 0)

/-- The local lower bound in the finite-column comparison can be checked
directly on *quantum* Gibbs magnetizations. Cyclic symmetry gives uniformity
over all times with only finitely many spatial sites. -/
theorem tfimPinnedQuantumMean_sub_ge_width (H : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (lo hi : Finset (Site (H+2))) (hd : Disjoint lo hi)
    (hbot : squarePinBottom H ⊆ lo) (htop : squarePinTop H ⊆ hi)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ x : Site (H+2), m < tfimPinnedQuantumMean (H+2) .free K g lo hi true
      (fun s => spin (s x))) :
    2*((H:ℝ)+2)*m^2 ≤ tfimPinnedQuantumMean (H+2) .free K g lo hi true (bondSum .free) -
      tfimPinnedQuantumMean (H+2) .free K g lo hi false (bondSum .free) := by
  have ht : ∀ᶠ M : ℕ in atTop, ∀ x : Site (H+2),
      m < fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo)
        (fkPinColumns M hi) (fkTrotterCoupling (b := .free) K g) true (fun s => spin (s (x,0))) := by
    apply eventually_all.mpr
    intro x
    exact (fkPinMeshExpectation_tendsto_quantumMean (H+2) .free K g hg lo hi hd true
      (fun s => spin (s x)) (fun _ => 0)).eventually_const_lt (hmag x)
  apply ge_of_tendsto ((fkPinMeshMean_tendsto (H+2) .free K g hg lo hi hd true).sub
    (fkPinMeshMean_tendsto (H+2) .free K g hg lo hi hd false))
  filter_upwards [ht] with M hM
  apply fkPinMeshMean_sub_ge_width H M K g hK hg lo hi hd hbot htop m hm
  rintro ⟨x,t⟩
  have htime := fkPinMeshExpectation_eq_transfer (H+2) M .free K g hg lo hi true
    (fun s => spin (s x)) t
  have hzero := fkPinMeshExpectation_eq_transfer (H+2) M .free K g hg lo hi true
    (fun s => spin (s x)) 0
  exact (hM x).le.trans_eq (hzero.trans htime.symm)

end TFIMCKG
