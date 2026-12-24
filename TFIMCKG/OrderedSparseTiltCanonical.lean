module
public import TFIMCKG.OrderedSparseTiltPhase

/-! Register the actual sparse field in the canonical box. Its uniform
field comparator is the original full-line quantum mean, whereas the
upper/lower normalizers come from the zero-line pinned Ising law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

def orderedSparseCanonicalLineField (R k : ℕ) (pos : Fin k → ℕ) (t : ℝ)
    (i : Fin (2*R+1)) : ℝ :=
  if ∃ j : Fin k, i.val = R+pos j then t else 0

theorem orderedSparseCanonicalLineField_nonneg_le {R k : ℕ} {pos : Fin k → ℕ}
    {t s : ℝ} (ht : 0≤t) (hts : t≤s) (i : Fin (2*R+1)) :
    0≤orderedSparseCanonicalLineField R k pos t i ∧
      orderedSparseCanonicalLineField R k pos t i≤s := by
  unfold orderedSparseCanonicalLineField
  split
  · exact ⟨ht,hts⟩
  · exact ⟨le_rfl,ht.trans hts⟩

def orderedSparseCanonicalQuantumPlus (R k : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) : ℝ :=
  orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
    (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v)) g
    (criticalBoxCenter R)

def orderedSparseCanonicalQuantumFree (R k : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) : ℝ :=
  orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine R) (fun _ => v) (orderedSparseCanonicalLineField R k pos t) g
    (criticalBoxCenter R)

/-- Transfer a finite Trotter GHS bound, using the actual quantum fixed-box limit. The single
local comparison hypothesis is only the finite Ising comparison of plus-minus-free responses,
not the resulting thermodynamic claim. -/
theorem orderedSparseCanonicalQuantum_compare_of_mesh
    (R k : ℕ) (pos : Fin k → ℕ) (v g t s : ℝ) (hg : 0<g)
    (hMesh : ∀ᶠ M : ℕ in atTop,
      0≤orderedCanonicalMeshLineResponse R M v g s ∧
      orderedCanonicalMeshLineResponse R M v g s≤
        orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
          (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
          (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
          g (criticalBoxCenter R) 0 -
        orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
          (orderedCanonicalLine R) (fun _ => v) (orderedSparseCanonicalLineField R k pos t)
          g (criticalBoxCenter R) 0) :
    0≤orderedCanonicalLineResponse R v g s ∧
      orderedCanonicalLineResponse R v g s≤
        orderedSparseCanonicalQuantumPlus R k pos v g t -
          orderedSparseCanonicalQuantumFree R k pos v g t := by
  have hd := orderedCanonicalMeshLineResponse_tendsto R v g s hg
  have hs := orderedLocalLineResponse_tendsto orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine R) (criticalExitInner R)) (orderedCanonicalLine R)
    (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
    (orderedSparseCanonicalLineField R k pos t) g hg (criticalBoxCenter R) (fun _ => 0)
  exact ⟨ge_of_tendsto hd (hMesh.mono (fun _ h => h.1)),
    le_of_tendsto_of_tendsto hd hs (hMesh.mono (fun _ h => h.2))⟩

theorem orderedSparseCanonicalQuantum_eq_of_raw
    (R k : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) (hg : 0<g)
    (pZ pA fZ fA : ℕ→ℝ) (zp ap zf af : ℝ) (hP : zp≠0) (hF : zf≠0)
    (hpZ : Tendsto pZ atTop (𝓝 zp)) (hpA : Tendsto pA atTop (𝓝 ap))
    (hfZ : Tendsto fZ atTop (𝓝 zf)) (hfA : Tendsto fA atTop (𝓝 af))
    (hp : ∀ᶠ M : ℕ in atTop, pA M / pZ M =
      orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
        (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
        (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
        g (criticalBoxCenter R) 0)
    (hf : ∀ᶠ M : ℕ in atTop, fA M / fZ M =
      orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
        (orderedCanonicalLine R) (fun _ => v) (orderedSparseCanonicalLineField R k pos t)
        g (criticalBoxCenter R) 0) :
    orderedSparseCanonicalQuantumPlus R k pos v g t = ap/zp ∧
      orderedSparseCanonicalQuantumFree R k pos v g t = af/zf := by
  constructor
  · apply tendsto_nhds_unique (orderedLocalGhostMeshMean_tendsto orderedRectBondSrc
      orderedRectBondDst (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
      (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
      g hg (criticalBoxCenter R) (fun _ => 0))
    exact (hpA.div hpZ hP).congr' hp
  · apply tendsto_nhds_unique (orderedLocalGhostMeshMean_tendsto orderedRectBondSrc
      orderedRectBondDst (orderedCanonicalLine R)
      (fun _ => v) (orderedSparseCanonicalLineField R k pos t)
      g hg (criticalBoxCenter R) (fun _ => 0))
    exact (hfA.div hfZ hF).congr' hf


/-- Unnormalized numerator and denominator as expectations in the
un-tilted box at fixed mesh; the first observable includes the
center spin iff `includeSpin` is true. -/
def orderedSparseRawMeshMoment {E V H : Type*} [Fintype E] [Fintype V] [Fintype H]
    (M : ℕ) (s d : E → V) (h : H → V) (J : E → ℝ) (B D : H → ℝ) (g : ℝ)
    (x : V) (includeSpin : Bool) : ℝ :=
  let src := ghostTrotterSrc (n:=M) s h
  let dst := ghostTrotterDst (H:=H) (n:=M) d
  let shift : GhostTrotterEdge V E H M → ℝ :=
    Sum.elim (fun _ => 0) (fun p => D p.1 / ((M:ℝ)+1))
  orderedGhostPinnedSpinAverage src dst (ghostTrotterStrength M J g B)
    (.inr ()) (fun σ =>
      (if includeSpin then spin (σ (.inl (x,0))) else 1) * orderedSpinFieldTilt src dst shift σ)

def orderedSparseCanonicalRawPlus (R k M : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) (spin : Bool) : ℝ :=
  orderedSparseRawMeshMoment M orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
    (fun _ => v) (Sum.elim (fun _ => 0) (fun _ => v))
    (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => 0))
    g (criticalBoxCenter R) spin

def orderedSparseCanonicalRawFree (R k M : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) (spin : Bool) : ℝ :=
  orderedSparseRawMeshMoment M orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine R) (fun _ => v) (fun _ => 0)
    (orderedSparseCanonicalLineField R k pos t) g (criticalBoxCenter R) spin

theorem orderedSparseCanonicalRawPlus_ratio (R k M : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) :
    orderedSparseCanonicalRawPlus R k M pos v g t true /
      orderedSparseCanonicalRawPlus R k M pos v g t false =
      orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
        (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
        (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
        g (criticalBoxCenter R) 0 := by
  have hB : (Sum.elim (fun _ => 0) (fun _ => v) +
        Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => 0) :
        Fin (2*R+1) ⊕ CriticalSquareExit R → ℝ) =
      Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v) := by
    funext i
    rcases i with i|i <;> simp only [Pi.add_apply,Sum.elim_inl,Sum.elim_inr,zero_add,add_zero]
  have h := (orderedLocalGhostMeshMean_sparseTilt M orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine R) (criticalExitInner R)) (fun _ => v)
    (Sum.elim (fun _ => 0) (fun _ => v))
    (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => 0)) g
    (criticalBoxCenter R) 0).symm
  rw [hB] at h
  simpa [orderedSparseCanonicalRawPlus,orderedSparseRawMeshMoment] using h

theorem orderedSparseCanonicalRawFree_ratio (R k M : ℕ) (pos : Fin k → ℕ) (v g t : ℝ) :
    orderedSparseCanonicalRawFree R k M pos v g t true /
      orderedSparseCanonicalRawFree R k M pos v g t false =
      orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
        (orderedCanonicalLine R) (fun _ => v) (orderedSparseCanonicalLineField R k pos t)
        g (criticalBoxCenter R) 0 := by
  have hB : (fun _ => (0:ℝ)) + orderedSparseCanonicalLineField R k pos t =
      orderedSparseCanonicalLineField R k pos t := by
    funext i
    exact zero_add _
  have h := (orderedLocalGhostMeshMean_sparseTilt M orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine R) (fun _ => v) (fun _ => 0)
    (orderedSparseCanonicalLineField R k pos t) g (criticalBoxCenter R) 0).symm
  rw [hB] at h
  simpa [orderedSparseCanonicalRawFree,orderedSparseRawMeshMoment] using h

end TFIMCKG
