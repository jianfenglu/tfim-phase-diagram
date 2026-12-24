module

public import TFIMCKG.OrderedSideRemoval

/-! The literal TFIM transfer on any finite spatial multigraph, including
free rectangles and graphs with deleted side bonds. Spatial edge labels are
retained, and paths are intrinsic on this precisely specified graph. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology BigOperators Matrix Matrix.Norms.Operator Classical

variable {V E : Type*} [Fintype V] [Fintype E]

def graphBondEnergy (src dst : E → V) (J : E → ℝ) (s : SpinConfig V) : ℝ :=
  ∑ e, J e * spin (s (src e)) * spin (s (dst e))

/-- Exact dimensionless finite-graph TFIM Hamiltonian with independent real
spatial couplings and a common transverse field. -/
def graphTFIM (src dst : E → V) (J : E → ℝ) (g : ℝ) :
    Matrix (SpinConfig V) (SpinConfig V) ℂ :=
  Matrix.diagonal (fun s => ((- graphBondEnergy src dst J s : ℝ) : ℂ)) +
    ((-g : ℝ) : ℂ) • ∑ x : V, pauliX x

theorem graphTFIM_isHermitian (src dst : E → V) (J : E → ℝ) (g : ℝ) :
    (graphTFIM src dst J g).IsHermitian := by
  unfold graphTFIM
  apply Matrix.IsHermitian.add
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    unfold IsSelfAdjoint
    funext s
    simp
  · apply Matrix.IsHermitian.smul
    · generalize (Finset.univ : Finset V) = S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx]
        exact Matrix.IsHermitian.add (pauliX_conjTranspose x) ih
    · simp [IsSelfAdjoint]

abbrev GraphFKVertex (V : Type*) (M : ℕ) := V × Fin (M+1)
abbrev GraphFKEdge (V E : Type*) (M : ℕ) := (E × Fin (M+1)) ⊕ GraphFKVertex V M

def graphFKSrc (src : E → V) : GraphFKEdge V E M → GraphFKVertex V M
  | .inl (e,t) => (src e,t)
  | .inr z => z

def graphFKDst (dst : E → V) : GraphFKEdge V E M → GraphFKVertex V M
  | .inl (e,t) => (dst e,t)
  | .inr (x,t) => (x,t+1)

def graphFKCoupling (M : ℕ) (J : E → ℝ) (g : ℝ) : GraphFKEdge V E M → ℝ
  | .inl (e,_) => J e / ((M+1 : ℕ) : ℝ)
  | .inr _ => trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ))

omit [Fintype V] [Fintype E] in
theorem graphFKCoupling_nonneg (M : ℕ) (J : E → ℝ) (g : ℝ) (hg : 0 < g)
    (hJ : ∀ e, 0 ≤ J e) (a : GraphFKEdge V E M) : 0 ≤ graphFKCoupling M J g a := by
  cases a with
  | inl p => exact div_nonneg (hJ p.1) (by positivity)
  | inr p =>
    exact fkTrotterCoupling_nonneg (L := 1) (b := .free) (K := 0) (by norm_num) hg
      (Sum.inr ((0,0),p.2))

def graphPinColumns (M : ℕ) (P : Finset V) : Finset (GraphFKVertex V M) :=
  P ×ˢ Finset.univ

omit [Fintype V] in
theorem graphPinColumns_disjoint (M : ℕ) {lo hi : Finset V} (hd : Disjoint lo hi) :
    Disjoint (graphPinColumns M lo) (graphPinColumns M hi) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,t⟩ hl hh
  exact Finset.disjoint_left.mp hd (by simpa [graphPinColumns] using hl)
    (by simpa [graphPinColumns] using hh)

abbrev GraphPinned (lo hi : Finset V) (v : Bool) := {s : SpinConfig V // fkPins lo hi v s}

instance graphPinnedFintype (lo hi : Finset V) (v : Bool) : Fintype (GraphPinned lo hi v) :=
  Fintype.ofFinite _

instance graphPinnedDecidableEq (lo hi : Finset V) (v : Bool) : DecidableEq (GraphPinned lo hi v) :=
  Classical.decEq _

omit [Fintype V] in
theorem graphPinned_nonempty {lo hi : Finset V} (hd : Disjoint lo hi) (v : Bool) :
    Nonempty (GraphPinned lo hi v) :=
  ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩

def graphPinnedHamiltonian (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (lo hi : Finset V) (v : Bool) : Matrix (GraphPinned lo hi v) (GraphPinned lo hi v) ℂ :=
  (graphTFIM src dst J g).submatrix Subtype.val Subtype.val

def graphPinnedPartition (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (lo hi : Finset V) (v : Bool) : ℝ :=
  partitionFunction (graphPinnedHamiltonian src dst J g lo hi v)

theorem graphPinnedPartition_pos (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool) :
    0 < graphPinnedPartition src dst J g lo hi v := by
  let _ := graphPinned_nonempty hd v
  exact partitionFunction_pos _ ((graphTFIM_isHermitian src dst J g).submatrix Subtype.val)

def graphTransfer (src dst : E → V) (J : E → ℝ) (g : ℝ) (M : ℕ) :
    Matrix (SpinConfig V) (SpinConfig V) ℂ :=
  exp (((M:ℝ)+1)⁻¹ • Matrix.diagonal (fun s => (graphBondEnergy src dst J s : ℂ))) *
  exp (((M:ℝ)+1)⁻¹ • ((g : ℂ) • ∑ x : V, pauliX x))

def graphPinnedTransfer (src dst : E → V) (J : E → ℝ) (g : ℝ) (M : ℕ)
    (lo hi : Finset V) (v : Bool) : Matrix (GraphPinned lo hi v) (GraphPinned lo hi v) ℂ :=
  (graphTransfer src dst J g M).submatrix Subtype.val Subtype.val

/-- The finite pressure limit is a convergence of the literal repeated
projection, not a postprocessing of the unpinned pressure. -/
theorem graphPinnedTransfer_tendsto (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool) :
    Tendsto (fun M => (graphPinnedTransfer src dst J g M lo hi v)^(M+1)) atTop
      (𝓝 (gibbsWeight (graphPinnedHamiltonian src dst J g lo hi v))) := by
  let _ := graphPinned_nonempty hd v
  let D : Matrix (SpinConfig V) (SpinConfig V) ℂ := Matrix.diagonal (fun s => (graphBondEnergy src dst J s : ℂ))
  let X : Matrix (SpinConfig V) (SpinConfig V) ℂ := (g : ℂ) • ∑ x : V, pauliX x
  have heq : D+X = -graphTFIM src dst J g := by
    dsimp only [D,X,graphTFIM]
    rw [neg_add]
    congr 1
    · ext i j; by_cases h : i=j <;> simp [h]
    · simp
  have h := tendsto_pinnedLieTrotter (Function.Embedding.subtype (fkPins lo hi v)) D X
  rw [heq] at h
  exact h

def graphTrajectories (V : Type*) (M : ℕ) :
    (Fin (M+1) → SpinConfig V) ≃ (GraphFKVertex V M → Bool) where
  toFun r z := r z.2 z.1
  invFun r t x := r (x,t)
  left_inv _ := rfl
  right_inv _ := by funext ⟨_,_⟩; rfl

omit [Fintype V] in
private theorem graphFKPins_trajectory (M : ℕ) (lo hi : Finset V) (v : Bool)
    (r : Fin (M+1) → SpinConfig V) :
    fkPins (graphPinColumns M lo) (graphPinColumns M hi) v (graphTrajectories V M r)
      ↔ ∀ t, fkPins lo hi v (r t) := by
  constructor
  · rintro ⟨a,b⟩ t
    exact ⟨fun x hx => a (x,t) (by simp [graphPinColumns,hx]),
      fun x hx => b (x,t) (by simp [graphPinColumns,hx])⟩
  · intro h
    constructor
    · rintro ⟨x,t⟩ hx
      exact (h t).1 x (by simpa [graphPinColumns] using hx)
    · rintro ⟨x,t⟩ hx
      exact (h t).2 x (by simpa [graphPinColumns] using hx)

private theorem graphTrajectorySum (M : ℕ) (lo hi : Finset V) (v : Bool)
    (F : (GraphFKVertex V M → Bool) → ℝ) :
    (∑ r : Fin (M+1) → GraphPinned lo hi v,
      F (graphTrajectories V M (fun t => (r t).1))) =
    ∑ s : GraphFKVertex V M → Bool,
      if fkPins (graphPinColumns M lo) (graphPinColumns M hi) v s then F s else 0 := by
  let p := fun r : Fin (M+1) → SpinConfig V => ∀ t, fkPins lo hi v (r t)
  let e : {r // p r} ≃ (Fin (M+1) → GraphPinned lo hi v) := Equiv.subtypePiEquivPi
  let τ := graphTrajectories V M
  calc
    _ = ∑ r : {r // p r}, F (τ r.1) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ r ∈ Finset.univ.filter p, F (τ r) :=
      (Finset.sum_subtype (Finset.univ.filter p) (fun r => by simp) (fun r => F (τ r))).symm
    _ = ∑ r : Fin (M+1) → SpinConfig V,
        (if fkPins (graphPinColumns M lo) (graphPinColumns M hi) v (τ r) then F (τ r) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      rw [graphFKPins_trajectory]
      split_ifs <;> rfl
    _ = _ := by apply Fintype.sum_equiv τ; intro; rfl

def graphTransferConstant (V : Type*) [Fintype V] (M : ℕ) (g : ℝ) : ℝ :=
  (trotterTemporalPrefactor (g / ((M+1 : ℕ) : ℝ))) ^ Fintype.card V

theorem graphTransferConstant_pos (V : Type*) [Fintype V] (M : ℕ) (g : ℝ) :
    0 < graphTransferConstant V M g := pow_pos (trotterTemporalPrefactor_pos _) _

theorem graphTransfer_apply (src dst : E → V) (J : E → ℝ) (g : ℝ) (hg : 0 < g) (M : ℕ)
    (r s : SpinConfig V) :
    graphTransfer src dst J g M r s =
      ((graphTransferConstant V M g *
        ((∏ e : E, Real.exp (J e / ((M+1 : ℕ) : ℝ) * spin (r (src e)) * spin (r (dst e)))) *
         ∏ x : V, Real.exp (trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) * spin (r x) * spin (s x)))) : ℝ) := by
  unfold graphTransfer
  have hsp : (((M:ℝ)+1)⁻¹ • Matrix.diagonal (fun s => (graphBondEnergy src dst J s : ℂ))) =
      Matrix.diagonal (fun s => ((((M:ℝ)+1)⁻¹ * graphBondEnergy src dst J s : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext a
    simp [Complex.real_smul]
  have hx : ((M:ℝ)+1)⁻¹ • ((g : ℂ) • ∑ x : V, pauliX x) =
      (((g / ((M+1 : ℕ) : ℝ)) : ℝ) : ℂ) • ∑ x : V, pauliX x := by
    ext a b
    simp [Complex.real_smul, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hsp,Matrix.exp_diagonal,Matrix.diagonal_mul,Pi.exp_def,hx,transverseExp_apply]
  simp only [← Complex.ofReal_mul,
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  have ht : 0 < g / ((M+1 : ℕ) : ℝ) := div_pos hg (by positivity)
  simp_rw [transverseKernelFactor_eq_ising _ ht]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  have h : ((M:ℝ)+1)⁻¹ * graphBondEnergy src dst J r =
      ∑ e, J e / ((M+1 : ℕ) : ℝ) * spin (r (src e)) * spin (r (dst e)) := by
    unfold graphBondEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    push_cast
    ring
  rw [h, Real.exp_sum]
  simp [graphTransferConstant]
  ring

theorem graphCyclicTransfer_eq_spinWeight (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (M : ℕ) (r : Fin (M+1) → SpinConfig V) :
    (∏ t, graphTransfer src dst J g M (r t) (r (t+1))).re =
    graphTransferConstant V M g^(M+1) * fkSpinWeight (graphFKSrc src) (graphFKDst dst)
      (graphFKCoupling M J g) (graphTrajectories V M r) := by
  simp_rw [graphTransfer_apply src dst J g hg M]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  unfold fkSpinWeight
  rw [Fintype.prod_sum_type,Finset.prod_mul_distrib]
  congr 1
  · rw [Fintype.prod_prod_type,Finset.prod_comm]
    rfl
  · rw [Fintype.prod_prod_type,Finset.prod_comm]
    rfl

/-- Mesh-exact normalized law on any time slice, with no dependency on the
location of the slice or on the shape of the finite spatial graph. -/
theorem graphFKExpectation_eq_transfer (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (M : ℕ) (lo hi : Finset V) (v : Bool) (F : SpinConfig V → ℝ) (t : Fin (M+1)) :
    let A := graphPinnedTransfer src dst J g M lo hi v
    fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo) (graphPinColumns M hi)
      (graphFKCoupling M J g) v (fun s => F (fun x => s (x,t))) =
      (∑ z : GraphPinned lo hi v, F z.val * ((A^(M+1)) z z).re) / (A^(M+1)).trace.re := by
  dsimp only
  let A := graphPinnedTransfer src dst J g M lo hi v
  let C := graphTransferConstant V M g ^ (M+1)
  let W := fkSpinWeight (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
  have h (G : SpinConfig V → ℝ) :
      (∑ z : GraphPinned lo hi v, G z.1*((A^(M+1)) z z).re) =
        C * ∑ s : GraphFKVertex V M → Bool,
          if fkPins (graphPinColumns M lo) (graphPinColumns M hi) v s then G (fun x => s (x,t)) * W s else 0 := by
    rw [← matrix_weighted_cyclic_sum_at_time A (fun z => G z.1) M t, ← graphTrajectorySum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have he := graphCyclicTransfer_eq_spinWeight src dst J g hg M (fun t => (r t).1)
    change (∏ t, A (r t) (r (t+1))).re = C * W (graphTrajectories V M (fun t => (r t).1)) at he
    rw [he]
    dsimp [graphTrajectories]
    ring
  have d : (A^(M+1)).trace.re =
      C * fkPinnedSpinPartition (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
        (graphPinColumns M hi) (graphFKCoupling M J g) v := by
    rw [Matrix.trace, Complex.re_sum]
    trans C * ∑ s : GraphFKVertex V M → Bool,
      if fkPins (graphPinColumns M lo) (graphPinColumns M hi) v s then W s else 0
    · simpa only [one_mul, Matrix.diag] using h (fun _ => 1)
    · unfold fkPinnedSpinPartition
      congr 1
      apply Finset.sum_congr (by ext; simp)
      intro z _
      by_cases hz : fkPins (graphPinColumns M lo) (graphPinColumns M hi) v z <;> simp [hz,W]
  change _ = (∑ z : GraphPinned lo hi v,F z.val * ((A^(M+1)) z z).re) / _
  rw [h,d,mul_div_mul_left _ _ (pow_ne_zero _ (graphTransferConstant_pos V M g).ne')]
  unfold fkPinnedExpectation
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro z _
  by_cases h : fkPins (graphPinColumns M lo) (graphPinColumns M hi) v z <;> simp [h,W]

/-- Exact trace normalization, derived with the same prefactor on each pin ensemble. -/
theorem graphPinnedTransfer_trace_eq (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (M : ℕ) (lo hi : Finset V) (v : Bool) :
    ((graphPinnedTransfer src dst J g M lo hi v)^(M+1)).trace.re =
      graphTransferConstant V M g^(M+1) *
        fkPinnedSpinPartition (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
          (graphPinColumns M hi) (graphFKCoupling M J g) v := by
  let A := graphPinnedTransfer src dst J g M lo hi v
  let C := graphTransferConstant V M g ^ (M+1)
  let W := fkSpinWeight (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
  change (A^(M+1)).trace.re = C * _
  rw [matrix_trace_pow_eq_cyclic_sum, Complex.re_sum]
  have h (r : Fin (M+1) → GraphPinned lo hi v) : (∏ t, A (r t) (r (t+1))).re =
      C * W (graphTrajectories V M (fun t => (r t).1)) :=
    graphCyclicTransfer_eq_spinWeight src dst J g hg M (fun t => (r t).1)
  simp_rw [h, ← Finset.mul_sum, graphTrajectorySum]
  unfold fkPinnedSpinPartition
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro z _
  by_cases hz : fkPins (graphPinColumns M lo) (graphPinColumns M hi) v z <;> simp [hz,W]

theorem graphPinnedSpinPartition_tendsto (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool) :
    Tendsto (fun M => graphTransferConstant V M g^(M+1) *
      fkPinnedSpinPartition (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
        (graphPinColumns M hi) (graphFKCoupling M J g) v) atTop
      (𝓝 (graphPinnedPartition src dst J g lo hi v)) := by
  have den : Continuous (fun A : Matrix (GraphPinned lo hi v) (GraphPinned lo hi v) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  simp_rw [← graphPinnedTransfer_trace_eq src dst J g hg]
  exact den.continuousAt.tendsto.comp (graphPinnedTransfer_tendsto src dst J g lo hi hd v)

theorem graphFKNoPinConnection_tendsto (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) :
    Tendsto (fun M => fkNoPinConnectionProbability (graphFKSrc src) (graphFKDst dst)
      (graphPinColumns M lo) (graphPinColumns M hi) (graphFKCoupling M J g)) atTop
      (𝓝 (graphPinnedPartition src dst J g lo hi false /
        graphPinnedPartition src dst J g lo hi true)) := by
  have h := (graphPinnedSpinPartition_tendsto src dst J g hg lo hi hd false).div
    (graphPinnedSpinPartition_tendsto src dst J g hg lo hi hd true)
    (graphPinnedPartition_pos src dst J g lo hi hd true).ne'
  apply h.congr
  intro M
  rw [Pi.div_apply, mul_div_mul_left _ _ (pow_ne_zero _ (graphTransferConstant_pos V M g).ne')]
  exact fkPinnedSpinPartition_ratio_eq_noConnection _ _ _ _ _

/-- Born expectation for any diagonal spin observable on the compressed
physical graph Hamiltonian. -/
def graphPinnedQuantumMean (src dst : E → V) (J : E → ℝ) (g : ℝ) (lo hi : Finset V)
    (v : Bool) (F : SpinConfig V → ℝ) : ℝ :=
  (∑ z : GraphPinned lo hi v, F z.val * (gibbsWeight (graphPinnedHamiltonian src dst J g lo hi v) z z).re) /
    graphPinnedPartition src dst J g lo hi v

theorem graphFKExpectation_tendsto_quantumMean (src dst : E → V) (J : E → ℝ) (g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool)
    (F : SpinConfig V → ℝ) (t : (M : ℕ) → Fin (M+1)) :
    Tendsto (fun M => fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
      (graphPinColumns M hi) (graphFKCoupling M J g) v (fun s => F (fun x => s (x,t M)))) atTop
      (𝓝 (graphPinnedQuantumMean src dst J g lo hi v F)) := by
  let num := fun A : Matrix (GraphPinned lo hi v) (GraphPinned lo hi v) ℂ =>
    ∑ z : GraphPinned lo hi v, F z.val * (A z z).re
  have hn : Continuous num := by
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_apply_apply z z))
  have hden : Continuous (fun A : Matrix (GraphPinned lo hi v) (GraphPinned lo hi v) ℂ =>
      A.trace.re) := Complex.continuous_re.comp continuous_id.matrix_trace
  have hw := graphPinnedTransfer_tendsto src dst J g lo hi hd v
  simp_rw [graphFKExpectation_eq_transfer src dst J g hg]
  exact (hn.continuousAt.tendsto.comp hw).div (hden.continuousAt.tendsto.comp hw)
    (graphPinnedPartition_pos src dst J g lo hi hd v).ne'

end TFIMCKG
