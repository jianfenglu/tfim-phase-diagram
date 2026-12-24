module
public import TFIMCKG.CriticalScaleAsymptotics
public import TFIMCKG.CriticalPhysicalRates

/-! A volume-free square-root clustering bound, rather than a
finite-volume log-squared estimate, is the single explicit dynamical
input. Logs, the capped-gap branch, the small-size range, and the CKG
entropy/trace comparisons are handled here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology Matrix ComplexOrder BigOperators

/-- Distances are actual open/periodic lattice distances, and the
correlation and rate are for the original Gaussian CKG parent. -/
def TFIMSquareRootClustering (K g : ℝ) : Prop :=
  ∃ C a : ℝ,0<C ∧ 0<a ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
    |criticalBornCorrelation L b K g x y|≤
      C*Real.exp (-a*((tfimCutGraph L b).dist y x:ℝ)*min (Real.sqrt (tfimGaussianKMSGap L b K g)) 1)

theorem critical_log_two_from_scalar_clustering_eventually (C a c s : ℝ)
    (hC : 0<C) (ha : 0<a) (hc : 0<c) (hs : 0<s) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ L : ℕ in atTop,∀ gap d : ℝ,0≤gap → c*L≤d →
      s/L≤C*Real.exp (-a*d*min (Real.sqrt gap) 1) →
      gap≤A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2 := by
  let q := 1+|Real.log C-Real.log s|
  let D := q/(a*c)
  have hq : 0<q := by unfold q; positivity
  have hD : 0<D := div_pos hq (mul_pos ha hc)
  refine ⟨D^2,sq_pos_of_pos hD,?_⟩
  have hcast : Tendsto (fun L : ℕ=>(L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun L : ℕ=>(L:ℝ)+2) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [hcast.eventually_ge_atTop x] with L hL
    linarith
  have hlogLarge := (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1
  have hraw := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hu
  have he : (fun L : ℕ=>Real.log ((L:ℝ)+2)^1/(1*((L:ℝ)+2)+ -2))=
      fun L : ℕ=>Real.log ((L:ℝ)+2)/(L:ℝ) := by
    funext L
    rw [pow_one,show 1*((L:ℝ)+2)+ -2=(L:ℝ) by ring]
  change Tendsto (fun L : ℕ=>Real.log ((L:ℝ)+2)^1/(1*((L:ℝ)+2)+ -2)) atTop (𝓝 0) at hraw
  rw [he] at hraw
  have hsmallT : Tendsto (fun L : ℕ=>D*Real.log ((L:ℝ)+2)/(L:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using hraw.const_mul D
  filter_upwards [eventually_ge_atTop (1:ℕ),hlogLarge,hsmallT.eventually_lt_const zero_lt_one]
    with L hL hlog hsmall
  intro gap d hgap hDist hsig
  change 1≤Real.log ((L:ℝ)+2) at hlog
  have hLr : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  let m := min (Real.sqrt gap) 1
  have hm : 0≤m := le_min (Real.sqrt_nonneg gap) zero_le_one
  have hLog := Real.log_le_log (div_pos hs hLr) hsig
  rw [Real.log_div hs.ne' hLr.ne',Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hLog
  change Real.log s-Real.log (L:ℝ)≤Real.log C+(-a*d*m) at hLog
  have hDist' : (a*c*(L:ℝ))*m≤a*d*m := by
    calc
      _ = (a*(c*(L:ℝ)))*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDist ha.le) hm
  have hLogL : Real.log (L:ℝ)≤Real.log ((L:ℝ)+2) :=
    Real.log_le_log hLr (by linarith)
  have hLogB : Real.log C-Real.log s+Real.log (L:ℝ)≤q*Real.log ((L:ℝ)+2) := by
    dsimp [q]
    nlinarith [le_abs_self (Real.log C-Real.log s),
      mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log C-Real.log s))]
  have hPaid0 : a*d*m≤Real.log C-Real.log s+Real.log (L:ℝ) := by linarith only [hLog]
  have hPaid : (a*c*(L:ℝ))*m≤q*Real.log ((L:ℝ)+2) :=
    hDist'.trans (hPaid0.trans hLogB)
  have hE : (D*Real.log ((L:ℝ)+2)/(L:ℝ))*(a*c*(L:ℝ))=q*Real.log ((L:ℝ)+2) := by
    unfold D
    field_simp [ha.ne',hc.ne',hLr.ne']
  have hm' : m≤D*Real.log ((L:ℝ)+2)/(L:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0<a*c*(L:ℝ) by positivity)).1
    rw [hE]
    simpa only [mul_comm m] using hPaid
  have hRoot : Real.sqrt gap≤D*Real.log ((L:ℝ)+2)/(L:ℝ) := by
    by_cases h : Real.sqrt gap≤1
    · simpa only [m,min_eq_left h] using hm'
    · have h' : 1≤Real.sqrt gap := le_of_lt (lt_of_not_ge h)
      have hh : 1≤D*Real.log ((L:ℝ)+2)/(L:ℝ) := by simpa only [m,min_eq_right h'] using hm'
      exact (not_le_of_gt hsmall hh).elim
  have hSq := (sq_le_sq₀ (Real.sqrt_nonneg gap) (Real.sqrt_nonneg gap |>.trans hRoot)).2 hRoot
  simpa only [Real.sq_sqrt hgap,div_pow,mul_pow] using hSq

theorem tfim_critical_gap_logTwo_of_clustering (K g c s : ℝ) (hc : 0<c) (hs : 0<s)
    (hCluster : TFIMSquareRootClustering K g) :
    ∃ A : ℝ, 0<A ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
      c*L≤((tfimCutGraph L b).dist y x:ℝ) →
      s/L≤|criticalBornCorrelation L b K g x y| →
      tfimGaussianKMSGap L b K g≤A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2 := by
  obtain ⟨C,a,hC,ha,h⟩ := hCluster
  obtain ⟨A,hA,hlarge⟩ := critical_log_two_from_scalar_clustering_eventually C a c s hC ha hc hs
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hlarge
  let w := fun L : ℕ=>Real.log ((L:ℝ)+2)^2/(L:ℝ)^2
  let raw := fun L : ℕ=>max 0 (max (tfimGaussianKMSGap L .free K g) (tfimGaussianKMSGap L .periodic K g)/w L)
  let S := ∑ L∈Finset.range L₀,raw L
  have hraw (L : ℕ) : 0≤raw L := le_max_left ..
  have hS : 0≤S := Finset.sum_nonneg (fun i _=>hraw i)
  refine ⟨A+S,by linarith,?_⟩
  intro L b x y hd hs'
  by_cases hzero : L=0
  · subst L
    exact Fin.elim0 x.1
  have hLn : 0<L := Nat.pos_of_ne_zero hzero
  have hL : (0:ℝ)<L := by exact_mod_cast hLn
  have hlog : 0<Real.log ((L:ℝ)+2) := Real.log_pos (by linarith)
  have hw : 0<w L := by dsimp [w]; positivity
  suffices hh : tfimGaussianKMSGap L b K g≤(A+S)*w L by
    simpa only [w,mul_div_assoc] using hh
  by_cases hbig : L₀≤L
  · have hh := hL₀ L hbig _ _ (tfimGaussianKMSGap_characterization L b K g hLn).1.le
      hd (hs'.trans (h L b x y))
    exact (hh.trans_eq (by dsimp [w]; ring)).trans
      (mul_le_mul_of_nonneg_right (show A≤A+S by linarith) hw.le)
  · have hidx : L∈Finset.range L₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hbig)
    have hlocal : raw L≤S := Finset.single_le_sum (fun i _=>hraw i) hidx
    have hmax : tfimGaussianKMSGap L b K g≤
        max (tfimGaussianKMSGap L .free K g) (tfimGaussianKMSGap L .periodic K g) := by
      cases b
      · exact le_max_left ..
      · exact le_max_right ..
    have hlocal' := (div_le_div_of_nonneg_right hmax hw.le).trans ((le_max_right _ _).trans hlocal)
    exact (div_le_iff₀ hw).mp (hlocal'.trans (by linarith))

end TFIMCKG
