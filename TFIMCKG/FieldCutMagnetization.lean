module
public import TFIMCKG.CriticalQuantumShell
public import TFIMCKG.FKCouplingMonotonicity
/-! Thermal/field cuts: exact field antitonicity of the finite-volume
longitudinal response. The permanent plus ghost carries only the physical
nonnegative longitudinal field, so positive volume-field magnetization is
not replaced by an unrelated two-point function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator
variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

private theorem field_tanh_mono {x y:ℝ} (h:x≤y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have hs : 0≤Real.sinh (y-x) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  rw [Real.sinh_sub] at hs
  linarith

private theorem field_tanh_pos {x:ℝ} (hx:0<x) : 0<Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos _)

theorem trotterTemporalIsing_antitone {x y:ℝ} (hx:0<x) (h:x≤y) :
    trotterTemporalIsing y ≤ trotterTemporalIsing x := by
  unfold trotterTemporalIsing
  linarith only [Real.log_le_log (field_tanh_pos hx) (field_tanh_mono h)]

theorem ghostTrotterMean_parameter_order (M : ℕ) (s d : E→V) (target : H→V)
    (J P : E→ℝ) (B C : H→ℝ) {g₁ g₂:ℝ} (hg : 0<g₁) (hg' : g₁≤g₂)
    (hJ : ∀e,0≤J e) (hP : ∀e,J e≤P e) (hB : ∀e,0≤B e) (hC : ∀e,B e≤C e)
    (x : V) (t : Fin (M+1)) :
    ghostTrotterMean M s d target J B g₂ x t ≤ ghostTrotterMean M s d target P C g₁ x t := by
  unfold ghostTrotterMean fkConnectionProb
  apply fkFreeAverage_coupling_mono
  · intro e
    cases e with
    | inl i => exact graphFKCoupling_nonneg M J g₂ (hg.trans_le hg') hJ i
    | inr i => exact div_nonneg (hB i.1) (by positivity)
  · rintro ((e|t)|h)
    · exact div_le_div_of_nonneg_right (hP e.1) (by positivity)
    · exact trotterTemporalIsing_antitone (div_pos hg (by positivity))
        (div_le_div_of_nonneg_right hg' (by positivity))
    · exact div_le_div_of_nonneg_right (hC h.1) (by positivity)
  · intro a;split <;> norm_num
  · intro a b hab
    by_cases ha: fkIntrinsicConnected (ghostTrotterSrc s target) (ghostTrotterDst d) a (.inr ()) (.inl (x,t))
    · simp [ha,fkIntrinsicConnected_mono hab ha]
    · simp only [ha,ite_false];split <;> norm_num

theorem ghostPinnedQuantumMean_field_continuous (s d : E→V) (target : H→V)
    (J : E→ℝ) (B : H→ℝ) (x : V) :
    Continuous (fun g : ℝ => ghostPinnedQuantumMean s d target J B g x) := by
  let src:=ghostFieldGraphSrc s target
  let dst:=ghostFieldGraphDst (H:=H) d
  let A:=Sum.elim J B
  let Q (g:ℝ):=graphPinnedHamiltonian src dst A g ∅ (extraGraphGhostSet V) true
  have hQ : Continuous Q := by
    apply continuous_matrix
    intro i j
    dsimp [Q,graphPinnedHamiltonian,graphTFIM,Matrix.add_apply,Matrix.smul_apply]
    fun_prop
  have hW : Continuous (fun g:ℝ=>gibbsWeight (Q g)) := NormedSpace.exp_continuous.comp hQ.neg
  let F (z:GraphPinned (∅:Finset (V⊕Unit)) (extraGraphGhostSet V) true):=spin (z.val (.inl x))
  have hnum : Continuous (fun g:ℝ=>∑ z,F z*(gibbsWeight (Q g) z z).re) := by
    apply continuous_finsetSum;intro z _
    exact continuous_const.mul (Complex.continuous_re.comp ((continuous_apply_apply z z).comp hW))
  have hden : Continuous (fun g:ℝ=>partitionFunction (Q g)) := Complex.continuous_re.comp hW.matrix_trace
  exact hnum.div hden (fun g=> (graphPinnedPartition_pos src dst A g ∅ (extraGraphGhostSet V) (by simp) true).ne')

/-- Simultaneous comparison in all three couplings: longitudinal and spatial
couplings promote order, transverse field suppresses it. No assumption
of monotonicity of a dynamical gap is made. -/
theorem ghostPinnedQuantumMean_parameter_order (s d : E→V) (target : H→V)
    (J P : E→ℝ) (B C : H→ℝ) {g₁ g₂:ℝ} (hg : 0≤g₁) (hg' : g₁≤g₂)
    (hJ : ∀e,0≤J e) (hP : ∀e,J e≤P e) (hB : ∀e,0≤B e) (hC : ∀e,B e≤C e)
    (x : V) : ghostPinnedQuantumMean s d target J B g₂ x ≤ ghostPinnedQuantumMean s d target P C g₁ x := by
  have hpos (a b : ℝ) (ha : 0<a) (hab : a≤b) :
      ghostPinnedQuantumMean s d target J B b x ≤ ghostPinnedQuantumMean s d target P C a x := by
    have h1:=ghost_trotterMean_tendsto_pinnedQuantum s d target J B b (ha.trans_le hab) x
    have h2:=ghost_trotterMean_tendsto_pinnedQuantum s d target P C a ha x
    apply le_of_tendsto_of_tendsto h1 h2
    exact Eventually.of_forall (fun M => ghostTrotterMean_parameter_order M s d target J P B C ha hab hJ hP hB hC x 0)
  let ε (n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hα : Tendsto (fun n:ℕ=>g₁+ε n) atTop (𝓝 g₁) := by simpa only [add_zero] using (hε.const_add g₁)
  have hβ : Tendsto (fun n:ℕ=>g₂+ε n) atTop (𝓝 g₂) := by simpa only [add_zero] using (hε.const_add g₂)
  exact le_of_tendsto_of_tendsto
    ((ghostPinnedQuantumMean_field_continuous s d target J B x).continuousAt.tendsto.comp hβ)
    ((ghostPinnedQuantumMean_field_continuous s d target P C x).continuousAt.tendsto.comp hα)
    (Eventually.of_forall (fun n=>hpos (g₁+ε n) (g₂+ε n) (by dsimp [ε];positivity) (by linarith)))
end TFIMCKG

