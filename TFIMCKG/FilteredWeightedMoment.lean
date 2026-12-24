module
public import TFIMCKG.PhysicalMomentTransfer
public import TFIMCKG.RegionalWeightedCTail

/-! The physical polynomial filter theorem acts on the literal weighted
superoperator required by the single-pair entropy derivative. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker ComplexOrder
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

def partnerSignedAdjoint (skew : Bool) (B : Matrix n n ℂ) : Prop :=
  Bᴴ=(if skew then -B else B)

def partnerSignedAction (skew : Bool) (A Y : Matrix n n ℂ) : Matrix n n ℂ :=
  if skew then A*Y+Y*Aᴴ else A*Y-Y*Aᴴ

private theorem fsInvH (R : (Matrix n n ℂ)ˣ) (h : (R : Matrix n n ℂ).IsHermitian) :
    (↑R⁻¹ : Matrix n n ℂ).IsHermitian := by
  let a : Matrix n n ℂ := R
  let b : Matrix n n ℂ := ↑R⁻¹
  have hr : b*a=1 := R.inv_val
  have hh := congrArg Matrix.conjTranspose hr
  change (b*a)ᴴ=(1 : Matrix n n ℂ)ᴴ at hh
  rw [Matrix.conjTranspose_mul,h.eq,Matrix.conjTranspose_one] at hh
  change bᴴ=b
  calc
    _=b*(a*bᴴ) := by rw [← mul_assoc,hr,one_mul]
    _=_ := by rw [hh,mul_one]

theorem partnerWeightedSigned (skew : Bool) (R : (Matrix n n ℂ)ˣ) (hR : (R : Matrix n n ℂ).IsHermitian)
    (B Y : Matrix n n ℂ) (hB : partnerSignedAdjoint skew B) :
    entropyWeightedComm R B Y=partnerSignedAction skew (entropyKrausConjugate R B) Y := by
  cases skew
  · change Bᴴ=B at hB
    unfold entropyWeightedComm partnerSignedAction entropyKrausConjugate
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hR.eq,(fsInvH R hR).eq,hB]
    simp only [Bool.false_eq_true,ite_false,mul_assoc]
  · change Bᴴ= -B at hB
    unfold entropyWeightedComm partnerSignedAction entropyKrausConjugate
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hR.eq,(fsInvH R hR).eq,hB]
    simp only [ite_true,Matrix.neg_mul,Matrix.mul_neg,sub_eq_add_neg,mul_assoc]

theorem entropyModularFilter_signed [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    (skew : Bool) (B : Matrix n n ℂ) (hb : partnerSignedAdjoint skew B) (t : ℝ) :
    partnerSignedAdjoint skew (entropyModularFilter H B t) := by
  cases skew
  · change Bᴴ=B at hb
    change (entropyModularFilter H B t)ᴴ=entropyModularFilter H B t
    rw [entropyModularFilter_adjoint,hb]
  · change Bᴴ= -B at hb
    change (entropyModularFilter H B t)ᴴ= -entropyModularFilter H B t
    rw [entropyModularFilter_adjoint,hb]
    have hh (U : Matrix n n ℂ) : entropyColumnAd Q (-U)= -entropyColumnAd Q U := by
      simp only [entropyColumnAd,Matrix.mul_neg,Matrix.neg_mul]; abel
    simp only [entropyModularFilter_eq,entropyBareFilter,hh,smul_neg,← neg_add,heisenbergTime,Matrix.neg_mul,Matrix.mul_neg]

omit [DecidableEq ι] in
private theorem fsHS (skew : Bool) (A : ι→Matrix n n ℂ) (Y : Matrix n n ℂ) :
    ∑ j,entropyTransportHSquared (partnerSignedAction skew (A j) Y) ≤
       4*‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
  cases skew
  · exact regionalHS_commutator_column A Y
  · exact regionalHS_anticommutator_column A Y

omit [DecidableEq n] in
private theorem fsDiff (skew : Bool) (A B Y : Matrix n n ℂ) :
    partnerSignedAction skew A Y-partnerSignedAction skew B Y=partnerSignedAction skew (A-B) Y := by
  cases skew <;> simp only [partnerSignedAction,ite_true,Bool.false_eq_true,ite_false,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.conjTranspose_sub] <;> abel

/-- The operational entropy-transport version of the polynomial moment
theorem. The hypotheses are on the actual left-dressed input list; the
conclusion is global and strictly-local approximation on *every* HS input,
for either the H or C endpoint, uniformly over Kraus rank. -/
theorem tfim_filtered_weighted_HS_moment_uniform (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (skew : Bool) (A : ι→SpinCutMatrix (Site L)) (D : ℝ),
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    (∀ j,partnerSignedAdjoint skew (A j)) →
    PhysicalColumnMoment b x (p+6) (fun j=>entropyKrausConjugate R (A j)) D →
    ∀ t : ℝ,
    let Z := C*(1+|t|)^p*D
    let F j := entropyModularFilter H (A j) t
    (∀ Y, ∑ j,entropyTransportHSquared (entropyWeightedComm R (F j) Y) ≤ 4*Z^2*entropyTransportHSquared Y) ∧
    ∀ r : ℕ, ∃ P : ι→SpinCutMatrix (Site L), (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
      ∀ Y,(1+(r:ℝ))^(2*p)*(∑ j,entropyTransportHSquared
        (partnerSignedAction skew (P j) Y - entropyWeightedComm R (F j) Y)) ≤ 4*Z^2*entropyTransportHSquared Y := by
  obtain ⟨C,hC,ht⟩ := tfim_entropyFilter_physical_moment_uniform.{uR} K g p
  refine ⟨C,hC,?_⟩
  intro ι _ _ L b x skew A D H R ha hA t Z F
  let V j := entropyKrausConjugate R (F j)
  obtain ⟨h₀,hr⟩ := ht L b x _ D hA t
  have hv (j) : V j=entropyModularFilter H (entropyKrausConjugate R (A j)) t := entropyModularFilter_dressing H (A j) t
  simp_rw [← hv] at h₀ hr
  have hR : (R : SpinCutMatrix (Site L)).IsHermitian := by
    change (entropyGibbsFourthUnit _ H : SpinCutMatrix (Site L)).IsHermitian
    rw [entropyGibbsFourthUnit_val]; exact (gibbsFourthRoot_posDef _ _).isHermitian
  have he j Y : entropyWeightedComm R (F j) Y=partnerSignedAction skew (V j) Y :=
    partnerWeightedSigned skew R hR _ _ (entropyModularFilter_signed H skew (A j) (ha j) t)
  have hY (Y : SpinCutMatrix (Site L)) : 0≤entropyTransportHSquared Y :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  constructor
  · intro Y
    simp_rw [he]
    exact (fsHS skew V Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) (by norm_num)) (hY Y))
  · intro r
    obtain ⟨P,hP,hd⟩ := hr r
    refine ⟨P,hP,?_⟩
    intro Y
    simp_rw [he,fsDiff]
    let Q j := P j-V j
    let d : ℝ := (1+(r:ℝ))^p
    have hdist : d*‖regionalKrausColumn Q‖ ≤ Z := hd
    have hd₀ : 0≤d := by dsimp [d]; positivity
    have hR₂ : (1+(r:ℝ))^(2*p)=d^2 := by dsimp [d]; rw [← pow_mul,mul_comm p 2]
    rw [hR₂]
    calc
      _ ≤ d^2*(4*‖regionalKrausColumn Q‖^2*entropyTransportHSquared Y) :=
        mul_le_mul_of_nonneg_left (fsHS skew Q Y) (sq_nonneg _)
      _ = 4*(d*‖regionalKrausColumn Q‖)^2*entropyTransportHSquared Y := by ring
      _ ≤ 4*Z^2*entropyTransportHSquared Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd₀ (norm_nonneg _)) hdist 2) (by norm_num)) (hY Y)

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_filtered_weighted_HS_moment (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (skew : Bool) (A : ι→SpinCutMatrix (Site L)) (D : ℝ),
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    (∀ j,partnerSignedAdjoint skew (A j)) →
    PhysicalColumnMoment b x (p+6) (fun j=>entropyKrausConjugate R (A j)) D →
    ∀ t : ℝ,
    let Z := C*(1+|t|)^p*D
    let F j := entropyModularFilter H (A j) t
    (∀ Y, ∑ j,entropyTransportHSquared (entropyWeightedComm R (F j) Y) ≤ 4*Z^2*entropyTransportHSquared Y) ∧
    ∀ r : ℕ, ∃ P : ι→SpinCutMatrix (Site L), (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
      ∀ Y,(1+(r:ℝ))^(2*p)*(∑ j,entropyTransportHSquared
        (partnerSignedAction skew (P j) Y - entropyWeightedComm R (F j) Y)) ≤ 4*Z^2*entropyTransportHSquared Y := by
  obtain ⟨C,hC,h⟩ := tfim_filtered_weighted_HS_moment_uniform K g p
  exact ⟨C,hC,h (ι:=ι)⟩

end TFIMCKG
