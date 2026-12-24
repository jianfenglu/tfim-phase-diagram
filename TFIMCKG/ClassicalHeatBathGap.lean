module
public import TFIMCKG.ClassicalDiagonalKMS
public import TFIMCKG.ClassicalOffDiagonalGap

/-! The classical intercept, with the actual optimized finite-volume
heat-bath relaxation rate (per site time), not a conditional comparison of
two abstract forms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder

def HasClassicalHeatBathPoincare {L : ℕ} (b : Boundary) (K c : ℝ) : Prop :=
  ∀f : ClassicalConfiguration L → ℝ, (∑s, classicalGibbsProb b K s * f s) = 0 →
    c * classicalCentredMoment b K f ≤ classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f

def classicalHeatBathGap (L : ℕ) (b : Boundary) (K : ℝ) : ℝ :=
  sSup {c : ℝ | HasClassicalHeatBathPoincare (L:=L) b K c}

private theorem zero_HB (L : ℕ) (b : Boundary) (K : ℝ) :
    HasClassicalHeatBathPoincare (L:=L) b K 0 := by
  intro f hf
  rw [zero_mul]
  unfold classicalDirichlet
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (classicalGibbsProb_pos b K s).le (classicalHeatBathFlipRate_pos _).le)
      (sq_nonneg _)

private theorem classical_spin_center {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L) :
    ∑ s : ClassicalConfiguration L, classicalGibbsProb b K s * spin (s x) = 0 := by
  have h := gibbsState_trace_pauliZ_zero L b K 0 x
  have he : pauliZ x = Matrix.diagonal (fun s => (spin (s x):ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [pauliZ,h]
  rw [classical_gibbs_diag,he,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal] at h
  exact_mod_cast h

private theorem classicalHeatBathPoincare_le_two (L : ℕ) (b : Boundary) (K c : ℝ) (hL : 0<L)
    (h : HasClassicalHeatBathPoincare (L:=L) b K c) : c ≤ 2 := by
  let x : Site L := (⟨0,hL⟩,⟨0,hL⟩)
  let f (s : ClassicalConfiguration L) := spin (s x)
  have hf (s : ClassicalConfiguration L) : f s^2 = 1 := by
    cases hs : s x <;> norm_num [f,spin,hs]
  have hm : classicalCentredMoment b K f=1 := by
    simp [classicalCentredMoment,hf,sum_classicalGibbsProb L b K]
  have hE : classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f ≤ 2 := by
    unfold classicalDirichlet
    rw [Finset.sum_eq_single x]
    · have hs : ∑ s, classicalGibbsProb b K s * classicalHBRate b K x s * (f (flip x s)-f s)^2 ≤
            ∑s : ClassicalConfiguration L, classicalGibbsProb b K s * 4 := by
        apply Finset.sum_le_sum
        intro s _
        have hh : (f (flip x s)-f s)^2 = 4 := by
          change (spin (flip x s x)-spin (s x))^2 = 4
          rw [flip_apply_same,spin_not]
          cases h : s x <;> norm_num [spin]
        rw [hh]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (classicalHeatBathFlipRate_le_one _)
          (classicalGibbsProb_pos b K s).le).trans_eq (mul_one _)) (by norm_num)
      rw [←Finset.sum_mul,sum_classicalGibbsProb L b K] at hs
      linarith
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro s _
      simp [f,flip_apply_ne hy.symm]
    · simp
  have hs := h f (classical_spin_center b K x)
  rw [hm,mul_one] at hs
  exact hs.trans hE

private theorem classical_form_smul {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (c : ℝ) (f : ClassicalConfiguration L → ℝ) :
    classicalDirichlet π (fun x s => c*r x s) f = c * classicalDirichlet π r f := by
  unfold classicalDirichlet
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem classical_eq_energy_eigen {L : ℕ} (b : Boundary) (K d : ℝ)
    (f : ClassicalConfiguration L → ℝ) (hv : ∀ s, ∑x, classicalCKGRate b K x s*(f (flip x s)-f s) = -d*f s) :
    classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f = d*classicalCentredMoment b K f := by
  rw [classicalDirichlet_pairing _ _ _ (classicalCKGRate_balance b K),Finset.sum_comm,classicalCentredMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = -(classicalGibbsProb b K s * f s) * ∑x, classicalCKGRate b K x s * (f (flip x s)-f s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _; ring
    _ = _ := by rw [hv]; ring

private theorem classical_eig_or_dephase (L : ℕ) (b : Boundary) (K d : ℝ) (hd : 0<d)
    (he : Module.End.HasEigenvalue (tfimGaussianVectorGenerator L b K 0) ((-d:ℝ):ℂ)) :
    2*classicalSingleFlipRate 0 ≤ d ∨
      ∃ f : ClassicalConfiguration L → ℝ, (∑s, classicalGibbsProb b K s*f s)=0 ∧
        0<classicalCentredMoment b K f ∧
        classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f = d*classicalCentredMoment b K f := by
  obtain ⟨A,hA,hA0,hv⟩ := exists_hermitian_observable_of_vector_eigenvalue
    (hamiltonian_isHermitian L b K 0) (pauliProposals L) (pauliProposals_isHermitian L) (-d) he
  by_cases ha : ∀s,A s s=0
  · exact Or.inl (tfim_zero_diag_eigen_rate_ge L b K d A hA0 ha hv)
  right
  let f (s : ClassicalConfiguration L) := (A s s).re
  have hre (s) : (f s:ℂ)=A s s := by
    apply Complex.conj_eq_iff_re.mp
    exact congrFun (congrFun hA.eq s) s
  have hcent : ∑s, classicalGibbsProb b K s*f s=0 := by
    have hstat : (gaussianHeisenberg (hamiltonian_isHermitian L b K 0) (pauliProposals L) A *
        gibbsState _ (hamiltonian_isHermitian L b K 0)).trace = 0 := by
      rw [←trace_mul_gaussianGenerator,gaussianGenerator_gibbsState_eq_zero _ _ (pauliProposals_isHermitian L),
        mul_zero,Matrix.trace_zero]
    rw [hv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hstat
    have tr0 := (mul_eq_zero.mp hstat).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hd.ne'))
    rw [classical_gibbs_diag,Matrix.trace] at tr0
    have h : (∑ s, ((classicalGibbsProb b K s * f s : ℝ):ℂ))=0 := by
      convert tr0 using 1
      apply Finset.sum_congr rfl
      intro s _
      simp [Matrix.diag,Matrix.mul_diagonal,hre,mul_comm]
    exact_mod_cast h
  have hpos : 0<classicalCentredMoment b K f := by
    push Not at ha
    obtain ⟨s,hs⟩ := ha
    have hf : f s ≠ 0 := by intro hf; apply hs; rw [←hre,hf,Complex.ofReal_zero]
    exact Finset.sum_pos' (fun t _ => mul_nonneg (classicalGibbsProb_pos b K t).le (sq_nonneg _))
      ⟨s,Finset.mem_univ s,mul_pos (classicalGibbsProb_pos b K s) (sq_pos_of_ne_zero hf)⟩
  refine ⟨f,hcent,hpos,classical_eq_energy_eigen b K d f ?_⟩
  intro s
  have hh := congrArg Complex.re (congrFun (congrFun hv s) s)
  change (tfimGaussianHeisenberg L b K 0 A s s).re = _ at hh
  rw [tfim_classical_heisenberg_diag,Complex.re_sum] at hh
  simpa [f,classicalCKGRate,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul] using hh

theorem tfim_zero_field_gap_heatBath_comparison (K : ℝ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ (L:ℕ) (b:Boundary), 0<L →
      c*classicalHeatBathGap L b K ≤ tfimGaussianKMSGap L b K 0 ∧
      tfimGaussianKMSGap L b K 0 ≤ C*classicalHeatBathGap L b K := by
  obtain ⟨lo,hlo,C,hC,hcmp⟩ := classical_rate_heatBath_comparison K
  let c := min lo (classicalSingleFlipRate 0)
  have hc : 0<c := lt_min hlo (classicalSingleFlipRate_pos 0)
  refine ⟨c,hc,C,hC,?_⟩
  intro L b hL
  let d := tfimGaussianKMSGap L b K 0
  let B := {v : ℝ | HasClassicalHeatBathPoincare (L:=L) b K v}
  have hbd : BddAbove B := ⟨2, fun a ha => classicalHeatBathPoincare_le_two L b K a hL ha⟩
  have hne : B.Nonempty := ⟨0,zero_HB L b K⟩
  have hforms (f : ClassicalConfiguration L → ℝ) :
      lo * classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f ≤
        classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f ∧
      classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f ≤
        C * classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f := by
    rw [←classical_form_smul,←classical_form_smul]
    constructor
    · exact classicalDirichlet_rate_mono _ (fun s => (classicalGibbsProb_pos b K s).le) _ _
        (fun x s => (hcmp _ (abs_classicalFlipEnergy_le b K x s)).1) f
    · exact classicalDirichlet_rate_mono _ (fun s => (classicalGibbsProb_pos b K s).le) _ _
        (fun x s => (hcmp _ (abs_classicalFlipEnergy_le b K x s)).2) f
  have hd := tfimGaussianKMSGap_characterization L b K 0 hL
  constructor
  · change c*sSup B ≤ d
    rw [mul_comm, ←le_div_iff₀ hc]
    apply csSup_le hne
    intro v hv
    rcases classical_eig_or_dephase L b K d hd.1 hd.2.1 with hZ|⟨f,hf,hv0,hE⟩
    · apply (le_div_iff₀ hc).mpr
      calc v*c ≤ 2*c := mul_le_mul_of_nonneg_right (classicalHeatBathPoincare_le_two L b K v hL hv) hc.le
           _ ≤ 2*classicalSingleFlipRate 0 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
           _ ≤ _ := hZ
    · have h := (mul_le_mul_of_nonneg_left (hv f hf) hlo.le).trans (hforms f).1
      rw [hE,←mul_assoc] at h
      have hv' := le_of_mul_le_mul_right h hv0
      apply (le_div_iff₀ hc).mpr
      by_cases hnon : 0 ≤ v
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hnon).trans (by simpa [mul_comm] using hv')
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnon) hc.le).trans hd.1.le
  · have hh : d/C ∈ B := by
      intro f hf
      rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
      exact (tfim_diagonal_poincare L b K hL f hf).trans (hforms f).2
    have hh' := le_csSup hbd hh
    exact (div_le_iff₀ hC).mp hh' |>.trans_eq (mul_comm _ _)

end TFIMCKG

