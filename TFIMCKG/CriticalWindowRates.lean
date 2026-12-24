module
public import TFIMCKG.CriticalWindowBorn
public import TFIMCKG.CriticalWindowDynamic
public import TFIMCKG.CriticalPhysicalRates
/-! The logarithmic disordered-side window, with the critical input an
explicit same-time two-point signal on the actual physical spatial box.
No thermodynamic-limit dynamical gap, or monotonicity of it, is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

theorem criticalWindow_perturbed_born_signal {L : ℕ} (b : Boundary) (x y : Site L)
    {P J g w s : ℝ} (hP : 0<P) (hPJ : P≤J) (hhalf : J≤2*P) (hg : 0≤g) (hs : 0<s)
    (hL : 0<L) (hwin : (J-P)*(L:ℝ)^2≤w*Real.log ((L:ℝ)+2))
    (hsig : s/(L:ℝ)≤|criticalBornCorrelation L b J g x y|) :
    s^2/((L:ℝ)+2)^(⌈24*w⌉₊+2)≤|criticalBornCorrelation L b P g x y| := by
  let u:=(L:ℝ)+2
  have hLu : (L:ℝ)≤u := by dsimp [u];linarith
  have hu : 1≤u := by dsimp [u];linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hu0 : 0<u := by linarith
  have hLpos : 0<(L:ℝ) := by exact_mod_cast hL
  let n:=⌈24*w⌉₊
  have hn : 24*w≤(n:ℝ) := Nat.le_ceil _
  have hcard : ((bonds L b).card:ℝ) ≤4*(L:ℝ)^2 := by exact_mod_cast classical_card_bonds_le L b
  have hfee : Real.exp (6*(J-P)*((bonds L b).card:ℝ))≤u^n := by
    rw [←Real.exp_log hu0,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left hcard (show 0≤6*(J-P) by linarith)
    have hhh:=mul_le_mul_of_nonneg_right hn (Real.log_nonneg hu)
    change (J-P)*(L:ℝ)^2≤w*Real.log u at hwin
    linarith only [hh,hhh,hwin]
  have hcmp:=criticalBornCorrelation_disordered_window b hP hPJ hhalf hg x y
  have hLo : 0≤criticalBornCorrelation L b P g x y :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hcmp) (Real.exp_pos _)
  have hsmall: s/u≤|criticalBornCorrelation L b J g x y| :=
    (div_le_div_of_nonneg_left hs.le hLpos hLu).trans hsig
  have hsq:= (sq_le_sq₀ (div_nonneg hs.le hu0.le) (abs_nonneg _)).mpr hsmall
  rw [sq_abs,div_pow] at hsq
  have hcomb := hsq.trans (hcmp.trans (mul_le_mul_of_nonneg_right hfee hLo))
  rw [div_le_iff₀ (sq_pos_of_pos hu0)] at hcomb
  rw [abs_of_nonneg hLo,div_le_iff₀ (by positivity : 0<((L:ℝ)+2)^(⌈24*w⌉₊+2)),pow_add]
  exact hcomb.trans_eq (by dsimp [n,u];ring)

/-- Uniform quadratic-volume norm bound for the attained spectral gap,
allowing the finitely many exceptional lattice sizes to be absorbed without
taking a supremum over a continuum of couplings. -/
theorem criticalWindow_gap_volume_cap :
    ∃ D>(0:ℝ),∀ (L : ℕ) (b : Boundary) (K g : ℝ),0<L→
      tfimGaussianKMSGap L b K g ≤D*(L:ℝ)^2 := by
  obtain ⟨C,hC,h⟩:=tfimSiteParent_uniform_size_cut_pos
  refine ⟨C+1,by linarith,?_⟩
  intro L b K g hL
  let δ:=tfimGaussianKMSGap L b K g
  obtain ⟨hδ,he,_,_⟩:=tfimGaussianKMSGap_characterization L b K g hL
  obtain ⟨z,hz,hz0⟩:=he.exists_hasEigenvector
  have hzn:=norm_pos_iff.mpr hz0
  have hEq := Module.End.mem_eigenspace_iff.mp hz
  let T:=(∑i : Site L,tfimSiteParent L b K g i)
  have hz' : T z=(δ:ℂ) • z := by
    rw [show T= _ from sum_tfimSiteParent L b K g]
    change -(tfimGaussianVectorGenerator L b K g z)=_
    rw [hEq];simp [δ]
  have hsum:=norm_sum_le (Finset.univ:Finset (Site L)) (tfimSiteParent L b K g)
  have hbound : ‖T‖ ≤ ∑ _ : Site L,(C+1) := hsum.trans (Finset.sum_le_sum (fun x _=>by
    have h₀ := (h L b K g x 0).1
    linarith [norm_nonneg (tfimSiteCutParent L b K g x 0)]))
  have hT := T.le_opNorm z
  rw [hz',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ] at hT
  change δ≤_
  apply (le_of_mul_le_mul_right hT hzn).trans
  simp at hbound
  linarith only [hbound]

/-- Proposition 5.6 up to its clearly identified equilibrium premise: the
critical square/torus has separated sites with inverse-linear signal. At
positive field the manuscript's critical shell theorem supplies this premise;
at zero field it may be supplied from the classical two-point theorem. -/
theorem tfim_disordered_window_rates_of_critical_signal {J g w c s : ℝ}
    (hJ : 0<J) (hg : 0≤g) (hw : 0<w) (hc : 0<c) (hs : 0<s)
    (hcrit : ∀ᶠ L : ℕ in atTop,∀ b : Boundary,∃ x y : Site L,
      c*(L:ℝ)≤((tfimCutGraph L b).dist y x:ℝ) ∧ s/(L:ℝ)≤|criticalBornCorrelation L b J g x y|) :
    ∃ A>(0:ℝ),∀ (L : ℕ) (b : Boundary),0<L→∀ P:ℝ,0≤P→P≤J→
      (J-P)*(L:ℝ)^2≤w*Real.log ((L:ℝ)+2) →
      let η:=A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2
      tfimGaussianKMSGap L b P g≤η ∧ (∀ α:ℝ, (∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
      α*umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b P g))≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b P g) (pauliProposals L) ρ)→α≤2*η) := by
  let M:=max J |g|
  have hM : 0≤M := hJ.le.trans (le_max_left _ _)
  let p:=⌈24*w⌉₊+2
  have hp : 1≤p := by dsimp [p];omega
  obtain ⟨A,hA,hbound⟩:=criticalWindow_polynomial_signal_eventually M c (s^2) p hp hM hc (sq_pos_of_pos hs)
  obtain ⟨D,hD,hcap⟩:=criticalWindow_gap_volume_cap
  have hevent : ∀ᶠ L : ℕ in atTop,∀ (b : Boundary) (P : ℝ),0≤P→P≤J→
      (J-P)*(L:ℝ)^2≤w*Real.log ((L:ℝ)+2) →
      tfimGaussianKMSGap L b P g≤A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2 := by
    filter_upwards [hcrit,hbound,eventually_ge_atTop (max 1 ⌈4*w/J⌉₊)] with L hcrit' hb hsize
    intro b P hP hPJ hw'
    have hL : 0<L := by omega
    have hLr : 0<(L:ℝ) := by exact_mod_cast hL
    have hL1 : 1≤(L:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hL)
    have hbig : 4*w/J≤(L:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hsize))
    have hbig':= (div_le_iff₀ hJ).mp hbig
    have hlog : Real.log ((L:ℝ)+2)≤2*L := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsmall : J≤2*P := by
      have h':=(hw'.trans (mul_le_mul_of_nonneg_left hlog hw.le))
      have hh : (J-P)*(L:ℝ)≤2*w := (mul_le_mul_iff_of_pos_right hLr).mp (by linarith only [h'])
      exact (mul_le_mul_iff_of_pos_right hLr).mp (by linarith only [hh,hbig'])
    have hpos : 0<P := by linarith
    obtain ⟨x,y,hd,hcor⟩:=hcrit' b
    apply hb P g (by dsimp [M]; exact max_le_max (by simpa [abs_of_nonneg hP] using hPJ) le_rfl) b x y hd
    exact criticalWindow_perturbed_born_signal b x y hpos hPJ hsmall hg hs hL hw' hcor
  obtain ⟨N,hN⟩:=eventually_atTop.mp hevent
  let F (L : ℕ):=Real.log ((L:ℝ)+2)^6/(L:ℝ)^2
  let S:=∑ L∈Finset.range N, max 0 (D*(L:ℝ)^2/F L)
  have hS : 0≤S:=Finset.sum_nonneg (fun i _=>le_max_left _ _)
  refine ⟨A+S,by linarith,?_⟩
  intro L b hL P hP hPJ hw' η
  have hLr : 0<(L:ℝ) := by exact_mod_cast hL
  have hlog : 0<Real.log ((L:ℝ)+2) := Real.log_pos (by linarith)
  have hF : 0<F L := by dsimp [F];positivity
  have hgap : tfimGaussianKMSGap L b P g≤η := by
    change _≤(A+S)*_/_
    rw [mul_div_assoc];change _≤(A+S)*F L
    by_cases hn:N≤L
    · have H:=hN L hn b P hP hPJ hw'
      exact (H.trans_eq (by dsimp [F];ring : A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2=A*F L)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hF.le)
    · have hsingle : max 0 (D*(L:ℝ)^2/F L)≤S := Finset.single_le_sum (fun (i:ℕ) _=>le_max_left (0:ℝ) (D*(i:ℝ)^2/F i))
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      have tmp : D*(L:ℝ)^2≤S*F L := (div_le_iff₀ hF).mp ((le_max_right _ _).trans hsingle)
      exact (hcap L b P g hL).trans (tmp.trans (mul_le_mul_of_nonneg_right (by linarith) hF.le))
  exact ⟨hgap,fun α hα=>(tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b P g α hL hα).trans (by linarith)⟩

end TFIMCKG

