module
public import TFIMCKG.RegionalPartnerColumns

/-! Real-time propagation of physical columns is estimated with the tester
evolved backwards, so no factor counts Kraus labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

def entropyColumnAd (Q A : Matrix n n ℂ) : Matrix n n ℂ := Q*A-A*Q

theorem regional_column_ad_le (Q : Matrix n n ℂ) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j => entropyColumnAd Q (A j))‖ ≤ 2*‖Q‖*‖regionalKrausColumn A‖ := by
  have half : (1/2:ℂ) • regionalKrausColumn (fun j => entropyColumnAd Q (A j)) =
      regionalKrausColumn (fun j => entropyTransportPartner Q (A j)) := rfl
  have h := regional_partner_column_le Q A
  rw [← half,norm_smul,norm_div,norm_one,Complex.norm_ofNat] at h
  linarith

omit [DecidableEq n] [DecidableEq ι] in
private theorem colGram (A : ι→Matrix n n ℂ) :
    (regionalKrausColumn A)ᴴ*regionalKrausColumn A=∑ j,(A j)ᴴ*A j := by
  ext i j; simp [regionalKrausColumn,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

omit [DecidableEq ι] in
theorem regional_heisenbergTime_column_norm {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A : ι→Matrix n n ℂ) (t : ℝ) :
    ‖regionalKrausColumn (fun j => heisenbergTime Q (A j) t)‖=‖regionalKrausColumn A‖ := by
  let B j := heisenbergTime Q (A j) t
  have he : (regionalKrausColumn B)ᴴ*regionalKrausColumn B =
      heisenbergTime Q ((regionalKrausColumn A)ᴴ*regionalKrausColumn A) t := by
    rw [colGram,colGram]
    simp only [B,heisenbergTime_conjTranspose H,← heisenbergTime_mul]
    simp only [heisenbergTime,Matrix.mul_sum,Matrix.sum_mul]
  have hn := congrArg norm he
  rw [norm_heisenbergTime_spectral Q _ H,Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  change ‖regionalKrausColumn B‖=‖regionalKrausColumn A‖
  nlinarith [norm_nonneg (regionalKrausColumn B),norm_nonneg (regionalKrausColumn A)]

omit [DecidableEq ι] in
theorem regional_reverse_tester {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A : ι→Matrix n n ℂ) (U : Matrix n n ℂ) (t : ℝ) :
    ‖regionalKrausColumn (fun j => entropyColumnAd U (heisenbergTime Q (A j) t))‖ =
      ‖regionalKrausColumn (fun j => entropyColumnAd (heisenbergTime Q U (-t)) (A j))‖ := by
  have hinv : heisenbergTime Q (heisenbergTime Q U (-t)) t=U := by
    have ham (s v : ℝ) : heisenbergTime Q (heisenbergTime Q U s) v=heisenbergTime Q U (v+s) := by
      simp only [heisenbergTime_eq_bohrMultiplier H,bohrMultiplier_comp]
      congr 1; funext ω; rw [← Complex.exp_add]; push_cast; ring_nf
    rw [ham,add_neg_cancel,heisenbergTime_zero]
  have hs (X Y : Matrix n n ℂ) : heisenbergTime Q (X-Y) t=heisenbergTime Q X t-heisenbergTime Q Y t := by
    simp only [heisenbergTime,Matrix.mul_sub,Matrix.sub_mul]
  have he j : entropyColumnAd U (heisenbergTime Q (A j) t)=
      heisenbergTime Q (entropyColumnAd (heisenbergTime Q U (-t)) (A j)) t := by
    simp only [entropyColumnAd,hs,heisenbergTime_mul,hinv]
  simp_rw [he]; exact regional_heisenbergTime_column_norm H _ t

/-- The tester may be cut entirely independently of the column source. The
hypothesis is ordinary commutation, not collective dynamical locality. -/
theorem regional_column_comm_of_reverse_cut {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    (A : ι→Matrix n n ℂ) (U V : Matrix n n ℂ) (hV : ∀ j,Commute V (A j)) (t : ℝ) :
    ‖regionalKrausColumn (fun j => entropyColumnAd U (heisenbergTime Q (A j) t))‖ ≤
      2*‖heisenbergTime Q U (-t)-V‖*‖regionalKrausColumn A‖ := by
  rw [regional_reverse_tester H]
  have he j : entropyColumnAd (heisenbergTime Q U (-t)) (A j)=entropyColumnAd (heisenbergTime Q U (-t)-V) (A j) := by
    simp only [entropyColumnAd,Matrix.mul_sub,Matrix.sub_mul,(hV j).eq]; abel
  simp_rw [he]
  exact regional_column_ad_le _ _

/-- For each single-site exterior Pauli, the LR estimate on its *reverse*
trajectory is already strong enough to control the whole forward column.
The coefficient is independent of the size of the column and of W. -/
theorem tfim_column_single_tester_lightCone (L : ℕ) (b : Boundary) (K g : ℝ) (y : Site L) (r : ℕ)
    (hr : 0<r) (W : Finset (Site L)) (hfar : Disjoint (spinLightConeBall b y r) W)
    (A : ι→SpinCutMatrix (Site L)) (hA : ∀ j,A j∈spinCutAlgebra (W : Set _)) (a : Fin 3) (t : ℝ) :
    let Q := hamiltonian L b K g
    let M := max |K| |g|
    ‖regionalKrausColumn (fun j => entropyColumnAd (pauliProposals L (y,a)) (heisenbergTime Q (A j) t))‖ ≤
      (2*(2+10*M)*min 1 (Real.exp (-((r:ℝ)-1)+(1+20*M*Real.exp 1)*|t|)))*‖regionalKrausColumn A‖ := by
  intro Q M
  let S := spinLightConeBall b y r
  let G := spinInteriorHamiltonian (bonds L b) S K g
  let U := pauliProposals L (y,a)
  have hys : y∈S := (mem_spinLightConeBall_iff_dist b y y r).mpr (by simpa)
  have hu : U∈spinCutAlgebra (S : Set _) := by
    fin_cases a
    · exact pauliX_mem_spinCutAlgebra hys
    · exact pauliY_mem_spinCutAlgebra hys
    · exact pauliZ_mem_spinCutAlgebra hys
  have hg : heisenbergTime G U (-t) ∈ spinCutAlgebra (S : Set _) :=
    heisenbergTime_mem_spinCutAlgebra _ (spinInterior_mem _ _ _ _) hu _
  apply (regional_column_comm_of_reverse_cut (hamiltonian_isHermitian L b K g) A U
    (heisenbergTime G U (-t)) (fun j => commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hfar) hg (hA j)) t).trans
  have he := tfim_pauli_realTimeCut_ball L b K g y r hr a (-t)
  simp only [abs_neg] at he
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)).trans_eq (by ring)

/-- The first modular derivative of a strictly W-local column only sees
terms incident to W, as a bound on the collective (not pointwise) norm. -/
theorem tfim_column_commutator_bound (L : ℕ) (b : Boundary) (K g : ℝ) (W : Finset (Site L))
    (A : ι→SpinCutMatrix (Site L)) (hA : ∀ j,A j∈spinCutAlgebra (W : Set _)) :
    ‖regionalKrausColumn (fun j => entropyColumnAd (hamiltonian L b K g) (A j))‖ ≤
      10*(W.card:ℝ)*(max |K| |g|)*‖regionalKrausColumn A‖ := by
  classical
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let D := (Finset.univ : Finset (CutTermLabel L b)).filter (fun j => ¬Disjoint (cutTermSupport j) W)
  let V := ∑ j∈D,J j
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hQ : ∑ j,J j=hamiltonian L b K g := by
    rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
    dsimp only [J,cutTermMatrix]; rw [add_comm]; congr 1; exact Finset.sum_attach _ _
  have hV (i : ι) : entropyColumnAd (hamiltonian L b K g) (A i) = entropyColumnAd V (A i) := by
    simp only [entropyColumnAd,← hQ,V,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ D) fun j _ hj => by
      have hd : Disjoint (cutTermSupport j) W := by simpa [D] using hj
      exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hd) (cutTerm_mem_support K g j) (hA i)).eq).symm
  have hn : ‖V‖≤5*(W.card:ℝ)*M := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ D,M := Finset.sum_le_sum fun j _ => cutTerm_norm_le K g j
      _ = (D.card:ℝ)*M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast tfim_incident_region_card b W) hM
  simp_rw [hV]
  exact (regional_column_ad_le V A).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg _)).trans_eq (by dsimp only [M]; ring))

/-- The second modular derivative of a shell pays exactly two local incidence
costs, not a global Hamiltonian norm or a Kraus-count factor. -/
theorem tfim_column_double_commutator (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) (ℓ : ℕ)
    (W : Finset (Site L)) (hW : W⊆spinLightConeBall b x ℓ)
    (A : ι→SpinCutMatrix (Site L)) (hA : ∀ j,A j∈spinCutAlgebra (W : Set _)) :
    let Q := hamiltonian L b K g
    let T := spinLightConeBall b x (ℓ+1)
    let M := max |K| |g|
    ‖regionalKrausColumn (fun j => entropyColumnAd Q (entropyColumnAd Q (A j)))‖ ≤
      (10*(T.card:ℝ)*M)*(10*(W.card:ℝ)*M)*‖regionalKrausColumn A‖ := by
  intro Q T M
  let F j := entropyColumnAd Q (A j)
  have hF j : F j∈spinCutAlgebra (T : Set _) :=
    (tfim_commutator_supported_and_cut L b K g x ℓ (ℓ+1) le_rfl W hW (A j) (hA j)).1
  calc
    _ ≤ (10*(T.card:ℝ)*M)*‖regionalKrausColumn F‖ := tfim_column_commutator_bound L b K g T F hF
    _ ≤ (10*(T.card:ℝ)*M)*(10*(W.card:ℝ)*M*‖regionalKrausColumn A‖) :=
      mul_le_mul_of_nonneg_left (tfim_column_commutator_bound L b K g W A hA)
        (by have hm : 0≤M := (abs_nonneg K).trans (le_max_left _ _); positivity)
    _ = _ := by ring

end TFIMCKG
