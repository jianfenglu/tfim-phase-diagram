module

public import TFIMCKG.OrderedTrotterLimit

/-! Pinning all time slices, not just the measured seam. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology BigOperators Matrix Matrix.Norms.Operator

/-- Restrict a matrix to the configurations indexed by an injection. The
restriction is linear and continuous but in general *not multiplicative*. -/
def matrixPinRestriction {I P : Type*} [Fintype I] [Fintype P]
    (e : P → I) : Matrix I I ℂ →L[ℝ] Matrix P P ℂ where
  toFun x := x.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_submatrix _ _

/-- The Lie--Trotter mesh with a projection onto the pinned subspace after
*each* step converges to the exponential of the compressed generator; it
need not be the compression of the exponential. -/
theorem tendsto_pinnedLieTrotter {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P] [Nonempty P] (e : P ↪ I) (a b : Matrix I I ℂ) :
    Tendsto (fun n : ℕ =>
      ((exp (((n : ℝ)+1)⁻¹ • a) * exp (((n : ℝ)+1)⁻¹ • b)).submatrix e e)^(n+1))
      atTop (𝓝 (exp ((a+b).submatrix e e))) := by
  let c := matrixPinRestriction (e : P → I)
  let U := fun t : ℝ => exp (t • a) * exp (t • b)
  have hd : HasDerivAt U (a+b) 0 := by
    have h := (hasDerivAt_exp_smul_const a (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const b (0 : ℝ))
    simp only [zero_smul, exp_zero, one_mul, mul_one, Pi.mul_def] at h
    exact h
  apply tendsto_chernoff_pow (fun t => c (U t)) (c (a+b))
  · change (U 0).submatrix e e = 1
    simp [U, Matrix.submatrix_one _ e.injective]
  · exact c.hasFDerivAt.comp_hasDerivAt 0 hd

/-- Matrix of the Hamiltonian with the *dynamics* restricted to the pinned
configurations, including its boundary-dependent diagonal interaction. -/
def tfimPinnedHamiltonian (L : ℕ) (b : Boundary) (K g : ℝ)
    {P : Type*} (e : P ↪ SpinConfig (Site L)) : Matrix P P ℂ :=
  (hamiltonian L b K g).submatrix e e

/-- The physical repeated transfer restricted at every time step converges to
the Boltzmann weight for the Hamiltonian with exactly those pins. -/
theorem tfimPinnedTrotter_tendsto (L : ℕ) (b : Boundary) (K g : ℝ) {P : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P] (e : P ↪ SpinConfig (Site L)) :
    Tendsto (fun M : ℕ => ((tfimTrotterTransfer L M b K g).submatrix e e)^(M+1))
      atTop (𝓝 (gibbsWeight (tfimPinnedHamiltonian L b K g e))) := by
  classical
  let D : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
    Matrix.diagonal (fun r => ((K * bondSum b r : ℝ) : ℂ))
  let X := (g : ℂ) • ∑ x : Site L, pauliX x
  have hDX : D + X = -hamiltonian L b K g := by
    unfold hamiltonian
    dsimp only [D, X]
    rw [neg_add]
    congr 1
    · ext i j
      by_cases h : i=j <;> simp [h]
    · simp
  have hstep (M : ℕ) : tfimTrotterTransfer L M b K g =
      exp (((M : ℝ)+1)⁻¹ • D) * exp (((M : ℝ)+1)⁻¹ • X) := by
    dsimp only [tfimTrotterTransfer, D, X]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← Matrix.diagonal_smul]
    congr 2
    · ext i j
      by_cases h : i=j <;> simp [h, Pi.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]; ring
    · ext i j
      simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, div_eq_mul_inv]
      ring
  have hres : (D+X).submatrix e e = -tfimPinnedHamiltonian L b K g e := by
    rw [hDX]; rfl
  simp only [hstep, gibbsWeight, ← hres]
  exact tendsto_pinnedLieTrotter e D X

/-- Trace of a power, summing all periodic trajectories once, with their
distinguished start at time zero. -/
theorem matrix_trace_pow_eq_cyclic_sum {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (n : ℕ) :
    (A^(n+1)).trace = ∑ r : Fin (n+1) → I, ∏ t, A (r t) (r (t+1)) := by
  classical
  simp only [Matrix.trace, Matrix.diag, matrix_pow_diag_eq_cyclic_sum]
  let e : I × (Fin n → I) ≃ (Fin (n+1) → I) := Fin.consEquiv (fun _ => I)
  rw [← Fintype.sum_prod_type' ]
  apply Fintype.sum_equiv e
  intro r
  rfl

/-- Lift two physical pin sets to whole time columns. -/
def fkPinColumns {L : ℕ} (M : ℕ) (q : Finset (Site L)) : Finset (FKTrotterVertex L M) :=
  q ×ˢ Finset.univ

theorem fkPins_columns_iff {L M : ℕ} (lo hi : Finset (Site L)) (v : Bool)
    (r : Fin (M+1) → SpinConfig (Site L)) :
    fkPins (fkPinColumns M lo) (fkPinColumns M hi) v (fkTrotterTrajectoryEquiv L M r)
      ↔ ∀ t, fkPins lo hi v (r t) := by
  classical
  constructor
  · rintro ⟨h₁,h₂⟩ t
    exact ⟨fun x hx => h₁ (x,t) (by simp [fkPinColumns,hx]),
      fun x hx => h₂ (x,t) (by simp [fkPinColumns,hx])⟩
  · intro h
    constructor
    · rintro ⟨x,t⟩ hx
      exact (h t).1 x (by simpa [fkPinColumns] using hx)
    · rintro ⟨x,t⟩ hx
      exact (h t).2 x (by simpa [fkPinColumns] using hx)

/-- Pinned spin configurations retain as dynamical coordinates exactly
the states compatible with the bottom/top row constraints. -/
abbrev FKPinnedConfig {L : ℕ} (lo hi : Finset (Site L)) (v : Bool) :=
  {s : SpinConfig (Site L) // fkPins lo hi v s}

noncomputable instance fkPinnedConfigFintype {L : ℕ} (lo hi : Finset (Site L)) (v : Bool) :
    Fintype (FKPinnedConfig lo hi v) := Fintype.ofFinite _

/-- Summing over trajectories of pinned configurations is the same as
summing over unconstrained trajectories and testing the pins at every slice. -/
private theorem pinned_path_sum {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T] (p : I → Prop)
    [Fintype {i // p i}] (w : (T → I) → ℝ) :
    (∑ r : T → {i // p i}, w (fun t => (r t).1)) =
      ∑ r : T → I, (Set.indicator {r : T → I | ∀ t, p (r t)} w r) := by
  classical
  let e : {r : T → I // ∀ t, p (r t)} ≃ (T → {i // p i}) := Equiv.subtypePiEquivPi
  calc
    _ = ∑ r : {r : T → I // ∀ t, p (r t)}, w r.1 := by
      symm
      apply Fintype.sum_equiv e
      intro r
      rfl
    _ = ∑ r ∈ Finset.univ.filter (fun r : T → I => ∀ t, p (r t)), w r :=
      (Finset.sum_subtype _ (fun r => by simp) w).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro r _
      by_cases h : ∀ t, p (r t) <;> simp [Set.indicator, h]

set_option maxHeartbeats 1000000 in
/-- Mesh-exact identification of the all-times pinned spin partition
with the trace on the pinned Hilbert space, with the physical common
prefactor shown explicitly. -/
theorem tfimPinnedTrotter_trace_eq_spinPartition (L M : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (lo hi : Finset (Site L)) (v : Bool) :
    let e : FKPinnedConfig lo hi v → SpinConfig (Site L) := Subtype.val
    (((tfimTrotterTransfer L M b K g).submatrix e e)^(M+1)).trace.re =
      tfimTrotterLinkConstant L M g ^ (M+1) *
      fkPinnedSpinPartition fkTrotterSrc fkTrotterDst (fkPinColumns M lo)
        (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) v := by
  classical
  dsimp only
  rw [matrix_trace_pow_eq_cyclic_sum, Complex.re_sum]
  have hp (r : Fin (M+1) → FKPinnedConfig lo hi v) :
      (∏ t : Fin (M+1), (tfimTrotterTransfer L M b K g).submatrix Subtype.val Subtype.val
        (r t) (r (t+1))).re =
      tfimTrotterLinkConstant L M g^(M+1) * fkTrotterSpinWeight L M b K g
        (fkTrotterTrajectoryEquiv L M (fun t => (r t).1)) := by
    exact congrArg Complex.re
      (tfimTrotterTraceProduct_eq_spinWeight L M b K g hg (fun t => (r t).1))
  simp_rw [hp, ← Finset.mul_sum]
  congr 1
  unfold fkPinnedSpinPartition
  rw [pinned_path_sum (fkPins lo hi v) (fun r => fkTrotterSpinWeight L M b K g
    (fkTrotterTrajectoryEquiv L M r))]
  let e := fkTrotterTrajectoryEquiv L M
  let W := fun s : FKTrotterVertex L M → Bool =>
    if fkPins (fkPinColumns M lo) (fkPinColumns M hi) v s then fkTrotterSpinWeight L M b K g s else 0
  calc
    _ = ∑ r : Fin (M+1) → SpinConfig (Site L), W (e r) := by
      apply Finset.sum_congr (by ext; simp)
      intro r _
      by_cases h : ∀ t, fkPins lo hi v (r t) <;>
        simp [Set.indicator, W, e, fkPins_columns_iff, h]
    _ = ∑ s : FKTrotterVertex L M → Bool, W s :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      apply Finset.sum_congr (by ext; simp)
      intro s _
      by_cases hs : fkPins (fkPinColumns M lo) (fkPinColumns M hi) v s <;>
        simp [W, hs, fkTrotterSpinWeight]

/-- The pinned finite-dimensional partition function, not the unconstrained
trace of a seam indicator. -/
def tfimPinnedPartition (L : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L))
    (v : Bool) : ℝ :=
  partitionFunction (tfimPinnedHamiltonian L b K g
    (Function.Embedding.subtype (fkPins lo hi v)))

/-- For both signs of the bottom pins the physical pinned trace is the
limit of the corresponding finite spin partition times the common mesh
normalizer. Disjointness ensures compatible pins. -/
theorem tfimPinnedSpinPartition_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool) :
    Tendsto (fun M : ℕ => tfimTrotterLinkConstant L M g ^ (M+1) *
      fkPinnedSpinPartition fkTrotterSrc fkTrotterDst (fkPinColumns M lo)
        (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) v)
      atTop (𝓝 (tfimPinnedPartition L b K g lo hi v)) := by
  classical
  let e := Function.Embedding.subtype (fkPins lo hi v)
  let _ : Nonempty (FKPinnedConfig lo hi v) := ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩
  have hw := tfimPinnedTrotter_tendsto L b K g e
  have den : Continuous (fun A : Matrix (FKPinnedConfig lo hi v) (FKPinnedConfig lo hi v) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  simp_rw [← tfimPinnedTrotter_trace_eq_spinPartition L _ b K g hg lo hi v]
  exact den.continuousAt.tendsto.comp hw

/-- The finite all-plus FK probability of no *intrinsic* open connection
between the pinned columns (a probability for ferromagnetic couplings;
the identity also holds for signed weights) tends to the ratio of the two quantum pinned
partition functions. This identifies the limiting probability without
claiming an estimate for its decay as the spatial volume grows. -/
theorem fkNoPinConnection_tendsto_partitionRatio (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) :
    Tendsto (fun M : ℕ => fkNoPinConnectionProbability fkTrotterSrc fkTrotterDst
      (fkPinColumns M lo) (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g))
      atTop (𝓝 (tfimPinnedPartition L b K g lo hi false /
        tfimPinnedPartition L b K g lo hi true)) := by
  classical
  let _ : Nonempty (FKPinnedConfig lo hi true) := ⟨⟨fun _ => true, by simp [fkPins]⟩⟩
  have hpos : 0 < tfimPinnedPartition L b K g lo hi true :=
    partitionFunction_pos _ ((hamiltonian_isHermitian L b K g).submatrix _)
  have h := (tfimPinnedSpinPartition_tendsto L b K g hg lo hi hd false).div
    (tfimPinnedSpinPartition_tendsto L b K g hg lo hi hd true) hpos.ne'
  apply h.congr (fun M => ?_)
  change (tfimTrotterLinkConstant L M g ^ (M+1) *
    fkPinnedSpinPartition fkTrotterSrc fkTrotterDst (fkPinColumns M lo)
    (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) false) /
    (tfimTrotterLinkConstant L M g ^ (M+1) *
    fkPinnedSpinPartition fkTrotterSrc fkTrotterDst (fkPinColumns M lo)
    (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) true) = _
  have hc : tfimTrotterLinkConstant L M g ^ (M+1) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')
  rw [mul_div_mul_left _ _ hc]
  exact fkTrotterPinnedRatio_eq_noConnection L M b K g (fkPinColumns M lo) (fkPinColumns M hi)

/-- With nonnegative couplings the joint weights are nonnegative, and
the finite intrinsic disconnection expression really is in [0,1]. -/
theorem fkNoPinConnectionProbability_mem_Icc {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    fkNoPinConnectionProbability src dst lo hi J ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h (ω : E → Bool) : 0 ≤ fkPinnedBondWeight src dst lo hi J true ω := by
    unfold fkPinnedBondWeight fkJointWeight
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact fkBondWeight_nonneg J hJ ω | rfl
  unfold fkNoPinConnectionProbability
  refine ⟨div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (Finset.sum_nonneg fun ω _ => h ω),
    div_le_one_of_le₀ (Finset.sum_le_sum fun ω _ => ?_) (Finset.sum_nonneg fun ω _ => h ω)⟩
  · split_ifs <;> first | exact h ω | rfl
  · split_ifs <;> first | rfl | exact h ω

/-- Hence on the quantum side opposite pins cannot increase the pinned
partition function ratio beyond one for ferromagnetic spatial coupling. -/
theorem tfimPinnedPartitionRatio_mem_Icc (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) :
    tfimPinnedPartition L b K g lo hi false / tfimPinnedPartition L b K g lo hi true
      ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (fkNoPinConnection_tendsto_partitionRatio L b K g hg lo hi hd)
    (Eventually.of_forall fun _ => fkNoPinConnectionProbability_mem_Icc _ _ _ _ _
      (fkTrotterCoupling_nonneg hK hg))

end TFIMCKG
