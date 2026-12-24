module
public import TFIMCKG.CriticalFiniteBoundaryLaw
public import TFIMCKG.CriticalFKImaginaryTime
public import TFIMCKG.CriticalOrderedSideLimit

/-! Compress the actual periodic time sum to time zero. The free interior
uses the literal finite TFIM mesh, and the only outer time assumption is
invariance of the ghost spin mean under its mark rotation. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator
variable {E : Type*} [Fintype E]

/-- FKG and a fully open temporal column compare any marked free pair
to its equal-time pair, with the exact mesh-uniform factor exp(2g). -/
theorem criticalMeshCorrelation_le_equalTime (L n : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (k : Fin (n+1)) :
    fkCriticalMeshCorrelation L n b K g x y k ≤
      Real.exp (2*g) * fkCriticalMeshCorrelation L n b K g x y 0 := by
  have h := fkTrotter_signal_to_sameTime b K g hK hg x y k
    (fkCriticalMeshCorrelation_mem_unit L n b K g hK hg x y k).1
    (le_refl (fkCriticalMeshCorrelation L n b K g x y k))
  change fkCriticalMeshCorrelation L n b K g x y k * Real.exp (-2*g) ≤
    fkCriticalMeshCorrelation L n b K g x y 0 at h
  have hi := mul_le_mul_of_nonneg_left h (Real.exp_pos (2*g)).le
  rw [← mul_assoc, mul_right_comm (Real.exp (2*g)), ← Real.exp_add] at hi
  have hzero : 2*g + -2*g = 0 := by ring
  simpa [hzero] using hi

/-- Exact spatial sum after the time-rotation step and comparison to equal
time. The factor (n+1) comes from the actual number of temporal slices. -/
theorem criticalPeriodic_exit_sum (L n : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (origin : Site L) (inner : E → Site L)
    (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (v : ℝ)
    (h : v ≤ ∑ p : E × Fin (n+1), Real.tanh (K / ((n : ℝ)+1)) *
      fkCriticalMeshCorrelation L n b K g origin (inner p.1) p.2 * m p.1) :
    v ≤ (((n : ℝ)+1) * Real.tanh (K / ((n : ℝ)+1))) *
      Real.exp (2*g) *
      ∑ e, fkCriticalMeshCorrelation L n b K g origin (inner e) 0 * m e := by
  have hj : 0 ≤ Real.tanh (K / ((n : ℝ)+1)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hK (by positivity))) (Real.cosh_pos _).le
  refine h.trans ?_
  calc
    _ ≤ ∑ p : E × Fin (n+1), Real.tanh (K / ((n : ℝ)+1)) *
        (Real.exp (2*g) * fkCriticalMeshCorrelation L n b K g origin (inner p.1) 0) *
        m p.1 := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (criticalMeshCorrelation_le_equalTime L n b K g hK hg origin (inner p.1) p.2) hj)
        (hm p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring

/-- Born two-point of the actual finite quantum Gibbs state at time zero. -/
def criticalBornCorrelation (L : ℕ) (b : Boundary) (K g : ℝ) (x y : Site L) : ℝ :=
  ∑ z : SpinConfig (Site L), spin (z x) * spin (z y) *
    orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) z

/-- Continuity from the ordered side uses the actual finite normalized
Gibbs law; it needs no continuity at infinite volume. -/
theorem criticalBornCorrelation_continuous (L : ℕ) (b : Boundary) (g : ℝ) (x y : Site L) :
    Continuous (fun K : ℝ => criticalBornCorrelation L b K g x y) := by
  classical
  let Q (K : ℝ) := hamiltonian L b K g
  have hQ : Continuous Q := by
    unfold Q hamiltonian
    apply Continuous.add _ continuous_const
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      fun_prop
    · simpa [Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  have hW : Continuous (fun K : ℝ => gibbsWeight (Q K)) := by
    have he : Continuous (NormedSpace.exp :
        Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ → _) := NormedSpace.exp_continuous
    exact he.comp hQ.neg
  have hZ : Continuous (fun K : ℝ => partitionFunction (Q K)) :=
    Complex.continuous_re.comp hW.matrix_trace
  unfold criticalBornCorrelation
  apply continuous_finsetSum
  intro z _
  apply continuous_const.mul
  have hz : Continuous (fun K : ℝ => (gibbsWeight (Q K) z z).re) :=
    Complex.continuous_re.comp ((continuous_apply_apply z z).comp hW)
  have hp (K : ℝ) : partitionFunction (Q K) ≠ 0 :=
    (partitionFunction_pos _ (hamiltonian_isHermitian L b K g)).ne'
  convert hz.div hZ hp using 1
  funext K
  simp only [orderedGibbsMass, gibbsState, Matrix.smul_apply, Complex.real_smul,
    Complex.re_ofReal_mul, div_eq_mul_inv]
  dsimp [Q]
  ring

/-- Ordered-side shell signal on the actual quantum Gibbs law, before
sending the strictly ordered coupling down to the curve. -/
theorem criticalPeriodicExit_of_ordered_limits (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (origin : Site L) (inner : E → Site L)
    (p : ℝ) (hp : 0 < p)
    (mM : ℕ → ℕ → Option E → ℝ) (m : ℕ → Option E → ℝ)
    (hmp : ∀ N j e, 0 ≤ mM N j (some e))
    (hm : ∀ N i, Tendsto (fun j => mM N j i) atTop (𝓝 (m N i)))
    (hthermo : ∀ i, Tendsto (fun N => m N i) atTop (𝓝 p))
    (hmesh : ∀ᶠ N : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      mM N j none ≤ ∑ q : E × Fin (j+1), Real.tanh (K / ((j : ℝ)+1)) *
        fkCriticalMeshCorrelation L j b K g origin (inner q.1) q.2 * mM N j (some q.1)) :
    1 ≤ K * Real.exp (2*g) * ∑ e, criticalBornCorrelation L b K g origin (inner e) := by
  refine criticalExit_of_positive_ordered_side K (Real.exp (2*g)) p hp
    (fun j e => fkCriticalMeshCorrelation L j b K g origin (inner e) 0)
    (fun e => criticalBornCorrelation L b K g origin (inner e)) mM m
    (fun e => fkTrotterSameTimeConnection_tendsto L b K g hg origin (inner e)) hm hthermo ?_
  filter_upwards [hmesh] with N hN
  filter_upwards [hN] with j h
  exact criticalPeriodic_exit_sum L j b K g hK hg origin inner
    (fun e => mM N j (some e)) (hmp N j) _ h

/-- Actual equal-time inverse-shell signal after taking the ordered
couplings down to their limiting point. Repeated boundary endpoints
are permitted; H counts edges, not distinct spin labels. -/
theorem criticalPeriodic_pair_at_limit (L : ℕ) (b : Boundary)
    (K : ℕ → ℝ) (Kc g H : ℝ) (hKc : 0 < Kc) (hH : 0 < H)
    (hcard : (Fintype.card E : ℝ) ≤ H)
    (origin : Site L) (inner : E → Site L)
    (hK : Tendsto K atTop (𝓝 Kc))
    (h : ∀ᶠ j : ℕ in atTop, 1 ≤ K j * Real.exp (2*g) *
      ∑ e, criticalBornCorrelation L b (K j) g origin (inner e)) :
    ∃ e : E, 1 / (Kc * Real.exp (2*g) * H) ≤
      criticalBornCorrelation L b Kc g origin (inner e) := by
  have hlim := criticalExit_at_limit_of_ordered_side K Kc (Real.exp (2*g))
    (fun j e => criticalBornCorrelation L b (K j) g origin (inner e))
    (fun e => criticalBornCorrelation L b Kc g origin (inner e))
    hK (fun e => (criticalBornCorrelation_continuous L b g origin (inner e)).continuousAt.tendsto.comp hK)
    h
  obtain ⟨e,_,he⟩ := critical_exit_sum_has_large_edge (Finset.univ : Finset E)
    (fun e => criticalBornCorrelation L b Kc g origin (inner e))
    (mul_pos hKc (Real.exp_pos _)) hH (by simpa using hcard) hlim
  exact ⟨e,he⟩

end TFIMCKG
