module
public import TFIMCKG.TFIMColumnLightCone
public import TFIMCKG.SpinInteriorTensor
public import TFIMCKG.EntropyFinite

/-! Identify the normalized Gibbs logarithm in the Chen–Ding–Lu filter
exactly, and bound each strict physical shell collectively after filtration. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

def entropyLogHalf [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) :=
  (1/2:ℂ) • matrixLog (gibbsState Q H) (gibbsState_posDef Q H)

private theorem lmExpCancel (a : Matrix n n ℂ) : NormedSpace.exp a*NormedSpace.exp (-a)=1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl a).neg_right,add_neg_cancel,NormedSpace.exp_zero]

private theorem lmTimeCenter (Q V A : Matrix n n ℂ) (hv : Commute Q V) (ha : Commute A V) (t : ℝ) :
    heisenbergTime (Q+V) A t=heisenbergTime Q A t := by
  let z : ℂ := Complex.I*(t:ℂ)
  let a := z • Q
  let b := z • V
  have hz : -Complex.I*(t:ℂ) = -z := neg_mul _ _
  have hcomm : Commute a b := (hv.smul_left z).smul_right z
  have hBA : Commute (NormedSpace.exp b) A := ((ha.smul_right z).exp_right).symm
  simp only [heisenbergTime,hz,smul_add,neg_smul]
  change NormedSpace.exp (a+b)*A*NormedSpace.exp (-a + -b)=NormedSpace.exp a*A*NormedSpace.exp (-a)
  rw [Matrix.exp_add_of_commute _ _ hcomm,add_comm (-a) (-b),Matrix.exp_add_of_commute _ _ hcomm.symm.neg_left.neg_right]
  calc
    _=NormedSpace.exp a*(NormedSpace.exp b*A)*(NormedSpace.exp (-b)*NormedSpace.exp (-a)) := by simp only [mul_assoc]
    _=NormedSpace.exp a*A*(NormedSpace.exp b*NormedSpace.exp (-b))*NormedSpace.exp (-a) := by rw [hBA.eq]; simp only [mul_assoc]
    _=_ := by rw [lmExpCancel,mul_one]

private theorem lmTimeScale (Q A : Matrix n n ℂ) (c t : ℝ) :
    heisenbergTime ((c:ℂ) • Q) A t=heisenbergTime Q A (c*t) := by
  simp only [heisenbergTime,smul_smul,Complex.ofReal_mul]
  rw [show Complex.I*(t:ℂ)*(c:ℂ)=Complex.I*((c:ℂ)*(t:ℂ)) by ring,
      show -Complex.I*(t:ℂ)*(c:ℂ)=-Complex.I*((c:ℂ)*(t:ℂ)) by ring]

theorem entropyLogHalf_split [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) :
    entropyLogHalf H = ((-1/2:ℂ) • Q) + (-(Real.log (partitionFunction Q):ℂ)/2) • (1 : Matrix n n ℂ) := by
  rw [entropyLogHalf,matrixLog_gibbsState,smul_sub,smul_neg]
  change -((1/2:ℂ) • Q)-(1/2:ℂ) • ((Real.log (partitionFunction Q):ℂ) • (1 : Matrix n n ℂ))=_
  rw [smul_smul,sub_eq_add_neg,← neg_smul,← neg_smul]
  congr 2 <;> ring

theorem entropyLogHalf_time [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    heisenbergTime (entropyLogHalf H) A t=heisenbergTime Q A (-t/2) := by
  rw [entropyLogHalf_split,lmTimeCenter _ _ A
    ((Commute.one_right _).smul_right _) ((Commute.one_right _).smul_right _)]
  have h := lmTimeScale Q A (-1/2) t
  push_cast at h
  convert h using 2; ring

theorem entropyLogHalf_ad [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A : Matrix n n ℂ) :
    entropyColumnAd (entropyLogHalf H) A=(-1/2:ℂ) • entropyColumnAd Q A := by
  simp only [entropyLogHalf_split,entropyColumnAd,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,smul_sub]; abel

/-- The actual Appendix A filter B(t), with ϑ=½logσ, on the physical algebra. -/
def entropyModularFilter [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) (B : Matrix n n ℂ) (t : ℝ) :=
  heisenbergTime (entropyLogHalf H) (B+entropyColumnAd (entropyLogHalf H) (entropyColumnAd (entropyLogHalf H) B)) t

def entropyBareFilter (Q B : Matrix n n ℂ) := B+(1/4:ℂ) • entropyColumnAd Q (entropyColumnAd Q B)

theorem entropyModularFilter_eq [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    entropyModularFilter H A t=heisenbergTime Q (entropyBareFilter Q A) (-t/2) := by
  simp only [entropyModularFilter,entropyBareFilter,entropyLogHalf_time,entropyLogHalf_ad]
  have h (B : Matrix n n ℂ) (z : ℂ) : entropyColumnAd Q (z • B)=z • entropyColumnAd Q B := by
    simp only [entropyColumnAd,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [h,smul_smul,show (-1/2:ℂ)*(-1/2)=1/4 by norm_num]

private theorem lmMono {s : Type*} [Fintype s] [DecidableEq s] {S T : Set s} (h : S⊆T) : spinCutAlgebra S≤spinCutAlgebra T := by
  apply Algebra.adjoin_mono; rintro _ ⟨x,hx,hP⟩; exact ⟨x,h hx,hP⟩

set_option maxHeartbeats 1000000 in
/-- The strictly local shell used in the entropy interpolation pays two
linear incidence factors for the log commutators, then the collective
real-time light cone. No summation against individual Kraus norms. -/
theorem tfim_filtered_physical_shell_uniform (K g : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ+2<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let M := max |K| |g|
    let v := 1+20*M*Real.exp 1
    let B := spinLightConeBall b x
    let U := (1+25*((B (ℓ+1)).card:ℝ)*((B ℓ).card:ℝ)*M^2)*‖regionalKrausColumn A‖
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ‖regionalKrausColumn (fun j => entropyModularFilter H (A j) t)‖ ≤ U ∧
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤ U*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) := by
  obtain ⟨C,hC,hl⟩ := tfim_physical_column_lightCone_uniform.{uR} K g
  refine ⟨C,hC,?_⟩
  intro ι _ _ L b x ℓ r hr A hA t S H M v B U E
  let Q := hamiltonian L b K g
  let D j := entropyColumnAd Q (entropyColumnAd Q (A j))
  let F j := entropyBareFilter Q (A j)
  have hb1 j : entropyColumnAd Q (A j)∈spinCutAlgebra ((B (ℓ+1)) : Set _) :=
    (tfim_commutator_supported_and_cut L b K g x ℓ (ℓ+1) le_rfl (B ℓ) (fun _ hy => hy) (A j) (hA j)).1
  have hbD j : D j∈spinCutAlgebra ((B (ℓ+2)) : Set _) :=
    (tfim_commutator_supported_and_cut L b K g x (ℓ+1) (ℓ+2) le_rfl (B (ℓ+1)) (fun _ hy => hy) (entropyColumnAd Q (A j)) (hb1 j)).1
  have hsub : (B ℓ : Set (Site L)) ⊆ (B (ℓ+2) : Set (Site L)) := by
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b x y (ℓ+2)).mpr ((mem_spinLightConeBall_iff_dist b x y ℓ).mp hy |>.trans_le (by omega))
  have hbA (j : ι) : A j∈spinCutAlgebra ((B (ℓ+2)) : Set _) := lmMono hsub (hA j)
  have hbF (j : ι) : F j∈spinCutAlgebra ((B (ℓ+2)) : Set _) := by
    let V := spinCutAlgebra ((B (ℓ+2)) : Set (Site L))
    change A j+(1/4:ℂ) • D j∈V
    exact V.add_mem (hbA j) (V.smul_mem (hbD j) (1/4:ℂ))
  have hh := tfim_column_double_commutator L b K g x ℓ (B ℓ) (fun _ hy => hy) A hA
  have hF₀ : ‖regionalKrausColumn F‖≤U := by
    change ‖regionalKrausColumn A+(1/4:ℂ) • regionalKrausColumn D‖≤U
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    change ‖regionalKrausColumn A‖+1/4*‖regionalKrausColumn D‖ ≤ _
    apply (add_le_add (le_refl ‖regionalKrausColumn A‖) (mul_le_mul_of_nonneg_left hh (by norm_num : 0≤(1/4:ℝ)))).trans_eq
    dsimp only [U,M,B]; ring
  simp only [entropyModularFilter_eq]
  constructor
  · rw [regional_heisenbergTime_column_norm H]; exact hF₀
  · obtain ⟨P,hP⟩ := hl L b x (ℓ+2) r hr F hbF (-t/2)
    refine ⟨P,hP.trans ?_⟩
    have ht : |-t/2|=|t|/2 := by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hE : -(r:ℝ)/2+((ℓ+2:ℕ):ℝ)+1+v*|-t/2|= -(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2) := by rw [ht]; push_cast; ring
    rw [hE]
    exact mul_le_mul_of_nonneg_right hF₀ (le_min (by norm_num) (mul_nonneg hC (Real.exp_pos _).le))

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_filtered_physical_shell (K g : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ+2<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let M := max |K| |g|
    let v := 1+20*M*Real.exp 1
    let B := spinLightConeBall b x
    let U := (1+25*((B (ℓ+1)).card:ℝ)*((B ℓ).card:ℝ)*M^2)*‖regionalKrausColumn A‖
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ‖regionalKrausColumn (fun j => entropyModularFilter H (A j) t)‖ ≤ U ∧
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤ U*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) := by
  obtain ⟨C,hC,h⟩ := tfim_filtered_physical_shell_uniform K g
  exact ⟨C,hC,h (ι:=ι)⟩

end TFIMCKG
