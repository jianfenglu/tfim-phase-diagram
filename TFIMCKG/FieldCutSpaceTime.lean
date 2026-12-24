module
public import TFIMCKG.FieldCutMagnetization
public import TFIMCKG.CriticalFKImaginaryTime
public import TFIMCKG.SpinCutGeometry
import all TFIMCKG.CriticalFKImaginaryTime
/-! The local equilibrium bound in §2.1: the actual finite Gibbs imaginary-time
longitudinal correlation increases in ferromagnetic coupling and decreases
in transverse field at each time separation. This transfers a disordered
endpoint spatial envelope uniformly to the full interaction ramp. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology BigOperators Matrix Matrix.Norms.Operator Classical Interval

theorem fieldCut_meshCorrelation_order (L M : ℕ) (b : Boundary) {J P g₁ g₂ : ℝ}
    (hJ : 0≤J) (hP : J≤P) (hg : 0<g₁) (hg' : g₁≤g₂)
    (x y : Site L) (k:Fin (M+1)) :
    fkCriticalMeshCorrelation L M b J g₂ x y k ≤ fkCriticalMeshCorrelation L M b P g₁ x y k := by
  unfold fkCriticalMeshCorrelation
  apply fkFreeAverage_coupling_mono
  · exact fkTrotterCoupling_nonneg hJ (hg.trans_le hg')
  · rintro (e|z)
    · exact div_le_div_of_nonneg_right hP (by positivity)
    · exact trotterTemporalIsing_antitone (div_pos hg (by positivity))
        (div_le_div_of_nonneg_right hg' (by positivity))
  · intro a;split <;> norm_num
  · intro a a' haa
    by_cases hc:fkIntrinsicConnected (fkTrotterSrc (L:=L) (M:=M) (b:=b)) fkTrotterDst a (x,0) (y,k)
    · simp [hc,fkIntrinsicConnected_mono haa hc]
    · simp only [hc,ite_false];split <;> norm_num

set_option maxHeartbeats 350000 in
private theorem fieldCut_mesh_eval (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0<g) (x y : Site L) (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
    Tendsto (fun n:ℕ=> fkCriticalMeshCorrelation L n b K g x y
      ⟨criticalRightMeshTime (n+1) u,fkCriticalRightTime_lt hu.2 n⟩)
      atTop (𝓝 (tfimCriticalTraceCorrelation L b K g x y u)) := by
  have h:=tfimTrotter_twoInsertionTrace_tendsto L b K g (pauliZ x) (pauliZ y)
    (fun n=>criticalRightMeshTime (n+1) u) u
    (fun n=>(fkCriticalRightTime_lt hu.2 n).le) (criticalRightMeshTime_tendsto hu.1)
  let j (n:ℕ) : Fin (n+1):=⟨criticalRightMeshTime (n+1) u,fkCriticalRightTime_lt hu.2 n⟩
  unfold tfimCriticalTraceCorrelation
  exact h.congr (fun n => (fkCriticalMeshCorrelation_eq_trace L n b K g hg x y (j n)).symm)

set_option maxHeartbeats 350000 in
theorem fieldCut_traceCorrelation_continuous (L : ℕ) (b : Boundary) (K : ℝ)
    (x y : Site L) (u : ℝ) :
    Continuous (fun g:ℝ=>tfimCriticalTraceCorrelation L b K g x y u) := by
  let Q (g:ℝ):=hamiltonian L b K g
  have hQ : Continuous Q := by unfold Q hamiltonian;fun_prop
  have he : Continuous (NormedSpace.exp : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ → _) := NormedSpace.exp_continuous
  have hW : Continuous (fun g:ℝ=>gibbsWeight (Q g)) := he.comp hQ.neg
  have hZ : Continuous (fun g:ℝ=>partitionFunction (Q g)) := Complex.continuous_re.comp hW.matrix_trace
  have h₁ : Continuous (fun g:ℝ=>exp ((1-u) • (-Q g))) := he.comp (hQ.neg.const_smul (1-u))
  have h₂ : Continuous (fun g:ℝ=>exp (u • (-Q g))) := he.comp (hQ.neg.const_smul u)
  have hn : Continuous (fun g:ℝ=>((exp ((1-u) • (-Q g)))*pauliZ x*(exp (u • (-Q g)))*pauliZ y).trace.re) :=
    Complex.continuous_re.comp (((h₁.mul_const (pauliZ x)).mul h₂).mul_const (pauliZ y)).matrix_trace
  unfold tfimCriticalTraceCorrelation
  exact hn.div hZ (fun g=>(partitionFunction_pos _ (hamiltonian_isHermitian L b K g)).ne')

theorem fieldCut_traceCorrelation_order (L : ℕ) (b : Boundary) {J P g₁ g₂ : ℝ}
    (hJ : 0≤J) (hP : J≤P) (hg : 0≤g₁) (hg' : g₁≤g₂)
    (x y : Site L) (u:ℝ) (hu:u∈Set.Icc (0:ℝ) 1) :
    0≤tfimCriticalTraceCorrelation L b J g₂ x y u ∧
    tfimCriticalTraceCorrelation L b J g₂ x y u ≤ tfimCriticalTraceCorrelation L b P g₁ x y u := by
  have hpos (a b' : ℝ) (ha:0<a) (hab:a≤b') :
      0≤tfimCriticalTraceCorrelation L b J b' x y u ∧
      tfimCriticalTraceCorrelation L b J b' x y u ≤ tfimCriticalTraceCorrelation L b P a x y u := by
    have hLo:=fieldCut_mesh_eval L b J b' (ha.trans_le hab) x y u hu
    have hHi:=fieldCut_mesh_eval L b P a ha x y u hu
    exact ⟨ge_of_tendsto hLo (Eventually.of_forall (fun n=>(fkCriticalMeshCorrelation_mem_unit L n b J b' hJ (ha.trans_le hab) x y _).1)),
      le_of_tendsto_of_tendsto hLo hHi (Eventually.of_forall (fun n=>fieldCut_meshCorrelation_order L n b hJ hP ha hab x y _))⟩
  let ε (n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hα : Tendsto (fun n:ℕ=>g₁+ε n) atTop (𝓝 g₁) := by simpa only [add_zero] using hε.const_add g₁
  have hβ : Tendsto (fun n:ℕ=>g₂+ε n) atTop (𝓝 g₂) := by simpa only [add_zero] using hε.const_add g₂
  have hlim:= (fieldCut_traceCorrelation_continuous L b J x y u).continuousAt.tendsto.comp hβ
  have ht (n:ℕ):=hpos (g₁+ε n) (g₂+ε n) (by dsimp [ε];positivity) (by linarith)
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall (fun n=>(ht n).1)),
    le_of_tendsto_of_tendsto hlim ((fieldCut_traceCorrelation_continuous L b P x y u).continuousAt.tendsto.comp hα)
      (Eventually.of_forall (fun n=>(ht n).2))⟩

/-- Exact use of sharpness's endpoint envelope: the constant and correlation
length are unchanged at every point of the interaction interpolation. -/
theorem fieldCut_disordered_endpoint_envelope (L : ℕ) (b : Boundary) {K g C ξ : ℝ}
    (hK : 0≤K) (hg : 0≤g) (x y : Site L)
    (hend : ∀u∈Set.Icc (0:ℝ) 1, tfimCriticalTraceCorrelation L b K g x y u≤
      C*Real.exp (-((tfimCutGraph L b).dist x y:ℝ)/ξ)) :
    ∀v∈Set.Icc (0:ℝ) 1,∀u∈Set.Icc (0:ℝ) 1,
      0≤tfimCriticalTraceCorrelation L b (K*(3*v^2-2*v^3)) g x y u ∧
      tfimCriticalTraceCorrelation L b (K*(3*v^2-2*v^3)) g x y u≤C*Real.exp (-((tfimCutGraph L b).dist x y:ℝ)/ξ) := by
  intro v hv u hu
  have hs : 0≤3*v^2-2*v^3 := by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv.2)]
  have hs' : 3*v^2-2*v^3≤1 := by nlinarith [mul_nonneg (sq_nonneg (1-v)) (show 0≤1+2*v by linarith [hv.1])]
  have h:=fieldCut_traceCorrelation_order L b (mul_nonneg hK hs) (mul_le_of_le_one_right hK hs') hg le_rfl x y u hu
  exact ⟨h.1,h.2.trans (hend u hu)⟩
end TFIMCKG

