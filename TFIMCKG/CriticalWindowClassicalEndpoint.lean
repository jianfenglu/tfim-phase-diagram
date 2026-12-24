module
public import TFIMCKG.CriticalWindowOptimalRates
public import TFIMCKG.CriticalFaceBudget
/-! Classical endpoint of spatial embedding, proved by continuity of the
actual finite Gibbs state as transverse field decreases to zero.  No
continuity of an infinite-volume threshold or of a mixing rate is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator

theorem criticalWindow_field_continuous (L : ℕ) (b : Boundary) (K : ℝ) (x y : Site L) :
    Continuous (fun g : ℝ=>criticalBornCorrelation L b K g x y) := by
  let Q (g:ℝ):=hamiltonian L b K g
  have hQ : Continuous Q := by unfold Q hamiltonian; fun_prop
  have hW : Continuous (fun g : ℝ => gibbsWeight (Q g)) := by
    have he : Continuous (NormedSpace.exp :
        Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ → _) := NormedSpace.exp_continuous
    exact he.comp hQ.neg
  have hZ : Continuous (fun g : ℝ => partitionFunction (Q g)) :=
    Complex.continuous_re.comp hW.matrix_trace
  unfold criticalBornCorrelation
  apply continuous_finsetSum
  intro z _
  apply continuous_const.mul
  have hz : Continuous (fun g : ℝ => (gibbsWeight (Q g) z z).re) :=
    Complex.continuous_re.comp ((continuous_apply_apply z z).comp hW)
  have hp (g : ℝ) : partitionFunction (Q g) ≠ 0 :=
    (partitionFunction_pos _ (hamiltonian_isHermitian L b K g)).ne'
  convert hz.div hZ hp using 1
  funext g
  simp only [orderedGibbsMass, gibbsState, Matrix.smul_apply, Complex.real_smul,
    Complex.re_ofReal_mul, div_eq_mul_inv]
  dsimp [Q]
  ring

theorem criticalWindow_born_le_upperSquare {L N : ℕ} (h : L≤N) (b : Boundary)
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (x y : Site L) :
    criticalBornCorrelation L .free K g x y ≤
      criticalBornCorrelation N b K g (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y) := by
  rcases hg.eq_or_lt with h0|hp
  · subst g
    let r (n:ℕ):ℝ:=1/((n:ℝ)+1)
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlo := (criticalWindow_field_continuous L .free K x y).continuousAt (x:=0) |>.tendsto.comp hr
    have hhi := (criticalWindow_field_continuous N b K (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y)).continuousAt (x:=0) |>.tendsto.comp hr
    exact le_of_tendsto_of_tendsto hlo hhi (Eventually.of_forall (fun n=>
      criticalBornCorrelation_le_upperSquare h b K (r n) hK (by dsimp [r];positivity) x y))
  · exact criticalBornCorrelation_le_upperSquare h b K g hK hp x y

theorem criticalWindow_spanning_of_shell (K g c : ℝ) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hc : 0 < c)
    (hs : ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      c / ((r : ℝ)+1) ≤ criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y)
    (L : ℕ) (hL : 8 ≤ L) (b : Boundary) :
    ∃ x y : Site L,
      (1/8 : ℝ)*(L:ℝ) ≤ ((tfimCutGraph L b).dist y x:ℝ) ∧
      c/(L:ℝ) ≤ |criticalBornCorrelation L b K g x y| := by
  let r : ℕ := L/4
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hb : 2*r+1 ≤ L := by dsimp [r]; omega
  have hrate : L ≤ 8*r := by dsimp [r]; omega
  obtain ⟨y,hy,hpair⟩ := hs r hr
  let O := upperSquareSiteEmbedding hb (criticalBoxCenter r)
  let Y := upperSquareSiteEmbedding hb y
  refine ⟨O,Y,?_,?_⟩
  · have hd := criticalBoxBoundary_separates hb b y hy
    have hcast : (r:ℝ) ≤ ((tfimCutGraph L b).dist O Y : ℝ) := by exact_mod_cast hd
    rw [SimpleGraph.dist_comm]
    have hb' : (L:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast hrate
    linarith
  · have hcomp := criticalWindow_born_le_upperSquare hb b K g hK hg (criticalBoxCenter r) y
    have hlen : (r:ℝ)+1 ≤ (L:ℝ) := by exact_mod_cast (by omega : r+1 ≤ L)
    exact (div_le_div_of_nonneg_left hc.le (by positivity) hlen).trans
      (hpair.trans (hcomp.trans (le_abs_self _)))
/-- A uniform static adapter for both field branches of the manuscript. -/
theorem tfim_disordered_infimum_optimal_rates_of_shell {J g s : ℝ}
    (hJ : 0<J) (hg : 0≤g) (hs : 0<s)
    (hshell : ∀ r:ℕ,2≤r→∃ y:Site (2*r+1),criticalBoxBoundary r y ∧
      s/((r:ℝ)+1)≤criticalBornCorrelation (2*r+1) .free J g (criticalBoxCenter r) y) :
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b:Boundary,
      let η:=D*δ*Real.log (1/δ)^5
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (J-δ) g} ≤η ∧
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianOrdinaryMLSI L b (J-δ) g} ≤2*η := by
  apply tfim_disordered_infimum_optimal_rates (c:=1/8) hJ hg (by norm_num) hs
  filter_upwards [eventually_ge_atTop (8:ℕ)] with L hL
  exact criticalWindow_spanning_of_shell J g s hJ.le hg hs hshell L hL

end TFIMCKG

