module
public import TFIMCKG.OrderedSparseRawPartition
public import TFIMCKG.OrderedSparseTiltEquilibrium

/-! Both fixed-box raw moments have their exact quantum limit, before
any growing-volume convergence is requested. This uses positive
pinned pressure normalization and the already-verified local
one-spin limit, without a fresh continuum path functional theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology BigOperators

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

private theorem orderedGhostTrotterStrength_field_add (M : ℕ) (J : E→ℝ)
    (B D : H→ℝ) (g : ℝ) :
    (ghostTrotterStrength (V:=V) M J g (B+D) : GhostTrotterEdge V E H M→ℝ) =
      ghostTrotterStrength M J g B + Sum.elim (fun _ => 0) (fun p => D p.1 / ((M:ℝ)+1)) := by
  funext e
  rcases e with e|⟨j,k⟩
  · simp only [ghostTrotterStrength,Pi.add_apply,Sum.elim_inl,add_zero]
  · simp only [ghostTrotterStrength,Pi.add_apply,Sum.elim_inr,add_div]

def orderedSparseQuantumRawMoment (s d : E→V) (h : H→V) (J : E→ℝ) (B D : H→ℝ)
    (g : ℝ) (x : V) (includeSpin : Bool) : ℝ :=
  (if includeSpin then orderedLocalGhostQuantumMean s d h J (B+D) g x else 1) *
    (orderedGhostPinnedQuantumPartition s d h J (B+D) g /
      orderedGhostPinnedQuantumPartition s d h J B g)

theorem orderedSparseRawMeshMoment_false (M : ℕ) (s d : E→V) (h : H→V)
    (J : E→ℝ) (B D : H→ℝ) (g : ℝ) (x : V) :
    orderedSparseRawMeshMoment M s d h J B D g x false =
      orderedGhostSpinPartition (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength M J g (B+D)) (.inr ()) /
      orderedGhostSpinPartition (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength M J g B) (.inr ()) := by
  unfold orderedSparseRawMeshMoment
  dsimp only
  simp only [Bool.false_eq_true,ite_false,one_mul]
  rw [orderedGhostPinnedSpinAverage_tilt_partition,← orderedGhostTrotterStrength_field_add]

theorem orderedSparseRawMeshMoment_true (M : ℕ) (s d : E→V) (h : H→V)
    (J : E→ℝ) (B D : H→ℝ) (g : ℝ) (x : V) :
    orderedSparseRawMeshMoment M s d h J B D g x true =
      orderedLocalGhostMeshMean M s d h J (B+D) g x 0 *
      orderedSparseRawMeshMoment M s d h J B D g x false := by
  have hden : 0<orderedSparseRawMeshMoment M s d h J B D g x false := by
    rw [orderedSparseRawMeshMoment_false]
    exact div_pos (orderedGhostPinnedSpinPartition_pos _ _ _ _)
      (orderedGhostPinnedSpinPartition_pos _ _ _ _)
  have ht := orderedLocalGhostMeshMean_sparseTilt M s d h J B D g x 0
  have h' : orderedLocalGhostMeshMean M s d h J (B+D) g x 0 =
      orderedSparseRawMeshMoment M s d h J B D g x true /
        orderedSparseRawMeshMoment M s d h J B D g x false := by
    simpa [orderedSparseRawMeshMoment] using ht
  exact ((eq_div_iff hden.ne').mp h').symm

theorem orderedSparseRawMeshMoment_tendsto
    (s d : E→V) (h : H→V) (J : E→ℝ) (B D : H→ℝ) (g : ℝ) (hg : 0<g)
    (x : V) (includeSpin : Bool) :
    Tendsto (fun M => orderedSparseRawMeshMoment M s d h J B D g x includeSpin) atTop
       (𝓝 (orderedSparseQuantumRawMoment s d h J B D g x includeSpin)) := by
  have hden := (orderedGhostSpinPartitionRatio_tendsto s d h J B (B+D) g hg).congr
    (fun M => (orderedSparseRawMeshMoment_false M s d h J B D g x).symm)
  cases includeSpin
  · simpa [orderedSparseQuantumRawMoment] using hden
  · have hmean := orderedLocalGhostMeshMean_tendsto s d h J (B+D) g hg x (fun _ => 0)
    have h := (hmean.mul hden).congr (fun M => (orderedSparseRawMeshMoment_true M s d h J B D g x).symm)
    simpa [orderedSparseQuantumRawMoment] using h


def orderedSparseCanonicalQuantumRawPlus (R k : ℕ) (pos : Fin k → ℕ)
    (v g t : ℝ) (includeSpin : Bool) : ℝ :=
  orderedSparseQuantumRawMoment orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
    (fun _ => v) (Sum.elim (fun _ => 0) (fun _ => v))
    (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => 0))
    g (criticalBoxCenter R) includeSpin

def orderedSparseCanonicalQuantumRawFree (R k : ℕ) (pos : Fin k → ℕ)
    (v g t : ℝ) (includeSpin : Bool) : ℝ :=
  orderedSparseQuantumRawMoment orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine R) (fun _ => v) (fun _ => 0)
    (orderedSparseCanonicalLineField R k pos t) g (criticalBoxCenter R) includeSpin

theorem orderedSparseQuantumRawMoment_noSpin_pos
    (s d : E→V) (h : H→V) (J : E→ℝ) (B D : H→ℝ) (g : ℝ) (x : V) :
    0<orderedSparseQuantumRawMoment s d h J B D g x false := by
  unfold orderedSparseQuantumRawMoment
  simp only [Bool.false_eq_true,ite_false,one_mul]
  exact div_pos (orderedGhostPinnedQuantumPartition_pos _ _ _ _ _ _)
    (orderedGhostPinnedQuantumPartition_pos _ _ _ _ _ _)

def orderedSparseRawBoxMoments_of_quantum_thermodynamic
    (v g t : ℝ) (hg : 0<g) (k : ℕ) (pos : Fin k→ℕ) (zp ap zm am : ℝ)
    (hpZ : Tendsto (fun R => orderedSparseCanonicalQuantumRawPlus R k pos v g t false) atTop (𝓝 zp))
    (hpA : Tendsto (fun R => orderedSparseCanonicalQuantumRawPlus R k pos v g t true) atTop (𝓝 ap))
    (hfZ : Tendsto (fun R => orderedSparseCanonicalQuantumRawFree R k pos v g t false) atTop
      (𝓝 ((zp+zm)/2)))
    (hfA : Tendsto (fun R => orderedSparseCanonicalQuantumRawFree R k pos v g t true) atTop
      (𝓝 ((ap+am)/2))) : OrderedSparseRawBoxMoments v g t k pos zp ap zm am where
  pZ R := orderedSparseCanonicalQuantumRawPlus R k pos v g t false
  pA R := orderedSparseCanonicalQuantumRawPlus R k pos v g t true
  fZ R := orderedSparseCanonicalQuantumRawFree R k pos v g t false
  fA R := orderedSparseCanonicalQuantumRawFree R k pos v g t true
  mesh := Eventually.of_forall fun R =>
    ⟨(orderedSparseQuantumRawMoment_noSpin_pos _ _ _ _ _ _ _ _).ne',
     (orderedSparseQuantumRawMoment_noSpin_pos _ _ _ _ _ _ _ _).ne',
     orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ _ hg _ false,
     orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ _ hg _ true,
     orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ _ hg _ false,
     orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ _ hg _ true⟩
  plusZ := hpZ
  plusA := hpA
  freeZ := hfZ
  freeA := hfA

end TFIMCKG
