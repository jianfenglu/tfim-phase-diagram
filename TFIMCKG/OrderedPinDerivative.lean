module

public import TFIMCKG.OrderedPinnedTrotter
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Pinned free energy derivatives for the finite Edwards--Sokal mesh.
This is the exact finite-volume interpolation entering the surface tension
argument; it is not a proof of spontaneous magnetization or its lower bound. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

section Finite
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The spin observable conjugate to a change of the edge couplings in
direction D; it is a sum of literal physical bond observables. -/
def fkDirectionalEnergy (src dst : E → V) (D : E → ℝ) (s : V → Bool) : ℝ :=
  ∑ e, D e * spin (s (src e)) * spin (s (dst e))

/-- Normalized spin expectation under a pair of actual pin constraints. -/
def fkPinnedExpectation (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (v : Bool) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ s : V → Bool, if fkPins lo hi v s then F s * fkSpinWeight src dst J s else 0) /
    fkPinnedSpinPartition src dst lo hi J v

/-- Any compatible pinning admits a strictly positive finite spin partition. -/
theorem fkPinnedSpinPartition_pos_of_disjoint (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E → ℝ) (v : Bool) :
    0 < fkPinnedSpinPartition src dst lo hi J v := by
  classical
  let s : V → Bool := fun x => if x ∈ lo then v else true
  have hpin : fkPins lo hi v s :=
    ⟨(by intro x hx; simp [s,hx]), (by intro x hx; simp [s, Finset.disjoint_right.mp hd hx])⟩
  unfold fkPinnedSpinPartition
  have hpos : 0 < (if fkPins lo hi v s then fkSpinWeight src dst J s else 0) := by
    rw [ite_eq_left hpin]; exact Finset.prod_pos (fun _ _ => Real.exp_pos _)
  apply hpos.trans_le
  apply Finset.single_le_sum (f := fun s : V → Bool =>
    if fkPins lo hi v s then fkSpinWeight src dst J s else 0) _ (Finset.mem_univ s)
  intro r _
  split_ifs <;> first | exact Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _) | rfl

omit [Fintype V] in
theorem fkSpinWeight_affine (src dst : E → V) (J D : E → ℝ) (t : ℝ) (s : V → Bool) :
    fkSpinWeight src dst (fun e => J e + t*D e) s =
      Real.exp (fkDirectionalEnergy src dst J s + t*fkDirectionalEnergy src dst D s) := by
  classical
  unfold fkSpinWeight fkDirectionalEnergy
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Exact derivative of the log partition at every value along an affine
edge interpolation, with spin, not cluster, observations and the normalizer
retained. -/
theorem hasDerivAt_log_fkPinnedSpinPartition (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J D : E → ℝ) (v : Bool) (t : ℝ) :
    HasDerivAt (fun a : ℝ => Real.log
      (fkPinnedSpinPartition src dst lo hi (fun e => J e + a*D e) v))
      (fkPinnedExpectation src dst lo hi (fun e => J e + t*D e) v
        (fkDirectionalEnergy src dst D)) t := by
  classical
  let Jt := fun (a : ℝ) (e : E) => J e + a*D e
  have hs (s : V → Bool) : HasDerivAt (fun a : ℝ => fkSpinWeight src dst (Jt a) s)
      (fkDirectionalEnergy src dst D s * fkSpinWeight src dst (Jt t) s) t := by
    simp only [Jt, fkSpinWeight_affine]
    have h := ((hasDerivAt_id t).mul_const (fkDirectionalEnergy src dst D s)).const_add
      (fkDirectionalEnergy src dst J s)
    simpa [Pi.mul_def, Pi.add_def, mul_comm] using h.exp
  have hZ : HasDerivAt (fun a : ℝ => fkPinnedSpinPartition src dst lo hi (Jt a) v)
      (∑ s : V → Bool, if fkPins lo hi v s then
        fkDirectionalEnergy src dst D s * fkSpinWeight src dst (Jt t) s else 0) t := by
    unfold fkPinnedSpinPartition
    apply HasDerivAt.fun_sum
    intro s _
    by_cases h : fkPins lo hi v s
    · simpa [h] using hs s
    · simpa [h] using hasDerivAt_const t (0 : ℝ)
  exact hZ.log (fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd (Jt t) v).ne'

/-- The derivative of the matching/opposite log partition ratio is the
difference of the corresponding *normalized* bond expectations. -/
theorem hasDerivAt_fkPinnedLogRatio (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J D : E → ℝ) (t : ℝ) :
    let P := fun (a : ℝ) v => fkPinnedSpinPartition src dst lo hi (fun e => J e+a*D e) v
    let mean := fun v => fkPinnedExpectation src dst lo hi (fun e => J e+t*D e) v
      (fkDirectionalEnergy src dst D)
    HasDerivAt (fun a => Real.log (P a true / P a false)) (mean true - mean false) t := by
  have hsub := (hasDerivAt_log_fkPinnedSpinPartition src dst lo hi hd J D true t).sub
    (hasDerivAt_log_fkPinnedSpinPartition src dst lo hi hd J D false t)
  dsimp only
  simp_rw [Real.log_div (fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd _ true).ne'
    (fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd _ false).ne']
  exact hsub

end Finite
/-- Direction of variation of the *spatial* coupling. There is one term
per bond per slice, divided by the number of slices, and no temporal term. -/
def fkTrotterSpatialDirection {L M : ℕ} {b : Boundary} :
    FKTrotterEdge L M b → ℝ
  | Sum.inl _ => ((M : ℝ)+1)⁻¹
  | Sum.inr _ => 0

theorem fkTrotterCoupling_affine {L M : ℕ} {b : Boundary} (K g : ℝ) :
    fkTrotterCoupling (L := L) (M := M) (b := b) K g =
      fun e => fkTrotterCoupling (b := b) 0 g e + K * fkTrotterSpatialDirection e := by
  funext e
  cases e <;> simp [fkTrotterCoupling, fkTrotterSpatialDirection, div_eq_mul_inv]

theorem fkDirectionalEnergy_spatial_eq_sliceAverage (L M : ℕ) (b : Boundary)
    (s : FKTrotterVertex L M → Bool) :
    fkDirectionalEnergy (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        fkTrotterSpatialDirection s =
      (∑ t : Fin (M+1), bondSum b (fun x => s (x,t))) / ((M : ℝ)+1) := by
  classical
  simp only [fkDirectionalEnergy, Fintype.sum_sum_type, fkTrotterSpatialDirection,
    zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [bondSum, Finset.univ_eq_attach (bonds L b), ← Finset.sum_attach (bonds L b)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [fkSpatialEdgePair_unordered e, Finset.prod_pair]
  · dsimp [fkTrotterSrc, fkTrotterDst]
    ring
  · exact (fkSpatialEdge_ends e).choose_spec.choose_spec.1

/-- The exact finite Trotter derivative in Lemma 3.4: varying K and
keeping g fixed yields the plus-minus difference of physical spatial bond
energies, with the correct imaginary-time mesh normalization. -/
theorem hasDerivAt_fkTrotterPinnedLogRatio (L M : ℕ) (b : Boundary) (K g : ℝ)
    (lo hi : Finset (FKTrotterVertex L M)) (hd : Disjoint lo hi) :
    let P := fun k v => fkPinnedSpinPartition fkTrotterSrc fkTrotterDst lo hi
      (fkTrotterCoupling (b := b) k g) v
    let E := fun (s : FKTrotterVertex L M → Bool) =>
      (∑ t : Fin (M+1), bondSum b (fun x => s (x,t))) / ((M : ℝ)+1)
    let mean := fun v => fkPinnedExpectation fkTrotterSrc fkTrotterDst lo hi
      (fkTrotterCoupling (b := b) K g) v E
    HasDerivAt (fun k => Real.log (P k true / P k false)) (mean true - mean false) K := by
  dsimp only
  have h := hasDerivAt_fkPinnedLogRatio fkTrotterSrc fkTrotterDst lo hi hd
    (fkTrotterCoupling (b := b) 0 g) fkTrotterSpatialDirection K
  dsimp only at h
  simp_rw [← fkTrotterCoupling_affine] at h
  simp_rw [← fkDirectionalEnergy_spatial_eq_sliceAverage L M b]
  exact h

/-- Expected spatial energy averaged over the time circle under the
actual pinned Trotter measure. -/
def fkPinMeshMean (L M : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L))
    (v : Bool) : ℝ :=
  fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo) (fkPinColumns M hi)
    (fkTrotterCoupling (b := b) K g) v (fun s : FKTrotterVertex L M → Bool =>
      (∑ t : Fin (M+1), bondSum b (fun x => s (x,t))) / ((M : ℝ)+1))

/-- Matching/opposite log partition ratio on the finite mesh. -/
def fkPinMeshLogRatio (L M : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L)) : ℝ :=
  let P := fun v => fkPinnedSpinPartition fkTrotterSrc fkTrotterDst
    (fkPinColumns M lo) (fkPinColumns M hi) (fkTrotterCoupling (b := b) K g) v
  Real.log (P true / P false)

private theorem disjoint_pinColumns {L : ℕ} (M : ℕ) {lo hi : Finset (Site L)} (hd : Disjoint lo hi) :
    Disjoint (fkPinColumns M lo) (fkPinColumns M hi) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro ⟨x,t⟩ hx hy
  exact Finset.disjoint_left.mp hd (show x ∈ lo by simpa [fkPinColumns] using hx)
    (by simpa [fkPinColumns] using hy)

private theorem continuous_fkPinMeshMean (L M : ℕ) (b : Boundary) (g : ℝ)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (v : Bool) :
    Continuous (fun k : ℝ => fkPinMeshMean L M b k g lo hi v) := by
  classical
  let J := fun k => fkTrotterCoupling (L := L) (M := M) (b := b) k g
  have hc (s : FKTrotterVertex L M → Bool) :
      Continuous (fun k : ℝ => fkSpinWeight fkTrotterSrc fkTrotterDst (J k) s) := by
    have he (k : ℝ) : fkSpinWeight fkTrotterSrc fkTrotterDst (J k) s =
        Real.exp (fkDirectionalEnergy fkTrotterSrc fkTrotterDst (J 0) s +
          k * fkDirectionalEnergy (fkTrotterSrc (b := b)) fkTrotterDst fkTrotterSpatialDirection s) := by
      conv_lhs => rw [show J k = _ from fkTrotterCoupling_affine (L := L) (M := M) (b := b) k g]
      exact fkSpinWeight_affine _ _ _ _ _ _
    simp_rw [he]
    fun_prop
  unfold fkPinMeshMean fkPinnedExpectation
  apply Continuous.div
  · apply continuous_finsetSum
    intro s _
    split_ifs <;> first | exact continuous_const.mul (hc s) | exact continuous_const
  · unfold fkPinnedSpinPartition
    apply continuous_finsetSum
    intro s _
    split_ifs <;> first | exact hc s | exact continuous_const
  · intro k
    exact (fkPinnedSpinPartition_pos_of_disjoint _ _ _ _ (disjoint_pinColumns M hd) _ v).ne'

/-- Exact integral identity for the finite pressure difference; no
interchange of differentiation with a limit is used. -/
theorem integral_fkPinMeshMean_sub_eq_logRatio_sub (L M : ℕ) (b : Boundary) (g : ℝ)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (k₀ k₁ : ℝ) :
    (∫ k in k₀..k₁, fkPinMeshMean L M b k g lo hi true - fkPinMeshMean L M b k g lo hi false) =
      fkPinMeshLogRatio L M b k₁ g lo hi - fkPinMeshLogRatio L M b k₀ g lo hi := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact hasDerivAt_fkTrotterPinnedLogRatio L M b x g _ _ (disjoint_pinColumns M hd)
  · exact ((continuous_fkPinMeshMean L M b g lo hi hd true).sub
      (continuous_fkPinMeshMean L M b g lo hi hd false)).intervalIntegrable _ _

theorem tfimPinnedPartition_pos (L : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (Site L))
    (hd : Disjoint lo hi) (v : Bool) : 0 < tfimPinnedPartition L b K g lo hi v := by
  classical
  let _ : Nonempty (FKPinnedConfig lo hi v) := ⟨⟨(fun x => if x ∈ lo then v else true),
    ⟨(by intro x hx; simp [hx]), (by intro x hx; simp [Finset.disjoint_right.mp hd hx])⟩⟩⟩
  exact partitionFunction_pos _ ((hamiltonian_isHermitian L b K g).submatrix _)

/-- Normalize *after* the pinned partition limit. The normalizer depends
on the temporal transverse coupling but not on the two pin choices. -/
theorem fkPinMeshLogRatio_tendsto (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) :
    Tendsto (fun M => fkPinMeshLogRatio L M b K g lo hi) atTop
      (𝓝 (Real.log (tfimPinnedPartition L b K g lo hi true /
        tfimPinnedPartition L b K g lo hi false))) := by
  have hp := tfimPinnedSpinPartition_tendsto L b K g hg lo hi hd true
  have hm := tfimPinnedSpinPartition_tendsto L b K g hg lo hi hd false
  have hp₀ := tfimPinnedPartition_pos L b K g lo hi hd true
  have hm₀ := tfimPinnedPartition_pos L b K g lo hi hd false
  apply ((hp.div hm hm₀.ne').log (div_pos hp₀ hm₀).ne').congr
  intro M
  unfold fkPinMeshLogRatio
  dsimp only [Function.comp_apply, Pi.div_apply]
  have hc : tfimTrotterLinkConstant L M g ^ (M+1) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')
  rw [mul_div_mul_left _ _ hc]

/-- Fixed-volume quantum pinned pressure difference *equals the limit of
the integrated measured plus/mixed spatial bond contrast*. The two finite
couplings may lie outside a perturbative regime. The equality does not
assume differentiability of the continuum limit or interchange two limits. -/
theorem integral_fkPinMeshMean_sub_tendsto_quantumLogRatio (L : ℕ) (b : Boundary)
    (g : ℝ) (hg : 0 < g) (lo hi : Finset (Site L)) (hd : Disjoint lo hi) (k₀ k₁ : ℝ) :
    let q := fun k => Real.log (tfimPinnedPartition L b k g lo hi true /
      tfimPinnedPartition L b k g lo hi false)
    Tendsto (fun M : ℕ => ∫ k in k₀..k₁,
      fkPinMeshMean L M b k g lo hi true - fkPinMeshMean L M b k g lo hi false)
      atTop (𝓝 (q k₁ - q k₀)) := by
  dsimp only
  simp_rw [integral_fkPinMeshMean_sub_eq_logRatio_sub L _ b g lo hi hd k₀ k₁]
  exact (fkPinMeshLogRatio_tendsto L b k₁ g hg lo hi hd).sub
    (fkPinMeshLogRatio_tendsto L b k₀ g hg lo hi hd)

end TFIMCKG
