module

public import TFIMCKG.EntropyTransport
public import TFIMCKG.KMSPairing

/-! Exact Kraus-list adjunction and normalization in Appendix A §7.2. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

private theorem entropyUnit_inv_isHermitian (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) :
    (↑R⁻¹ : Matrix n n ℂ).IsHermitian := by
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  have hrs : r * s = 1 := R.val_inv
  have hsr : s * r = 1 := R.inv_val
  have hh := congrArg Matrix.conjTranspose hsr
  change (s * r)ᴴ = (1 : Matrix n n ℂ)ᴴ at hh
  rw [Matrix.conjTranspose_mul, hR.eq, Matrix.conjTranspose_one] at hh
  change sᴴ = s
  calc
    sᴴ = s * (r * sᴴ) := by rw [← mul_assoc, hsr, one_mul]
    _ = s := by rw [hh, mul_one]

/-- Conjugate a Kraus operator by an invertible dressing matrix. -/
def entropyKrausConjugate (R : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (R : Matrix n n ℂ) * B * (↑R⁻¹ : Matrix n n ℂ)

/-- The KMS-adjoint Kraus operator, where S is the square root of the reference. -/
def entropyKrausDual (S : (Matrix n n ℂ)ˣ) (Γ : Matrix n n ℂ) : Matrix n n ℂ :=
  entropyKrausConjugate S Γᴴ

/-- The paired fourth-root dressing gives the original list after its adjoint
is dressed back, rather than its (generally different) KMS adjoint. -/
theorem entropyKrausConjugate_adjoint_back (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : Matrix n n ℂ) :
    entropyKrausConjugate R (entropyKrausConjugate R Γᴴ)ᴴ = Γ := by
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  have hrs : r * s = 1 := R.val_inv
  have hsr : s * r = 1 := R.inv_val
  have hr : rᴴ = r := hR.eq
  have hs : sᴴ = s := (entropyUnit_inv_isHermitian R hR).eq
  change r * (r * Γᴴ * s)ᴴ * s = Γ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hr, hs]
  rw [← mul_assoc, hrs, one_mul, mul_assoc Γ, hrs, mul_one]

/-- Dressing twice by the fourth root is the KMS-dual dressing by its square. -/
theorem entropyKrausConjugate_twice (R : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    entropyKrausConjugate R (entropyKrausConjugate R B) =
      entropyKrausConjugate (R * R) B := by
  unfold entropyKrausConjugate
  rw [Units.val_mul, mul_inv_rev, Units.val_mul]
  simp only [mul_assoc]

/-- Weighted pairing with arbitrary Hermitian invertible reference square root S. -/
def entropyKrausKMS (S : Matrix n n ℂ) (X Y : Matrix n n ℂ) : ℂ :=
  (Xᴴ * S * Y * S).trace

/-- The KMS adjoint of a finite Kraus channel has the dual rotated Kraus list. -/
theorem entropyKrausChannel_kms_dual (S : (Matrix n n ℂ)ˣ)
    (hS : ((S : Matrix n n ℂ)).IsHermitian)
    (Γ : ι → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    entropyKrausKMS (S : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
    entropyKrausKMS (S : Matrix n n ℂ) (entropyKrausChannel (fun a => entropyKrausDual S (Γ a)) X) Y := by
  let s : Matrix n n ℂ := S
  let t : Matrix n n ℂ := ↑S⁻¹
  have hst : s * t = 1 := S.val_inv
  have hts : t * s = 1 := S.inv_val
  have hs : sᴴ = s := hS.eq
  have ht : tᴴ = t := (entropyUnit_inv_isHermitian S hS).eq
  unfold entropyKrausKMS entropyKrausChannel
  simp only [Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  let G := Γ a
  change (Xᴴ * s * (Gᴴ * Y * G) * s).trace =
    (((s * Gᴴ * t)ᴴ * X * (s * Gᴴ * t))ᴴ * s * Y * s).trace
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, ht, mul_assoc]
  rw [← mul_assoc t s, hts, one_mul]
  rw [Matrix.trace_mul_comm t]
  rw [show (G * (s * (Xᴴ * (s * (Gᴴ * (Y * s)))))) * t =
      G * (s * (Xᴴ * (s * (Gᴴ * Y)))) * (s * t) by simp only [mul_assoc],
    hst, mul_one, Matrix.trace_mul_comm G]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm s]
  simp only [mul_assoc]

/-- A KMS-symmetric channel and the KMS-dual Kraus list define the same channel. -/
theorem entropyKrausChannel_eq_dual_of_kms_symmetric (S : (Matrix n n ℂ)ˣ)
    (hS : ((S : Matrix n n ℂ)).IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      entropyKrausKMS (S : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
        entropyKrausKMS (S : Matrix n n ℂ) (entropyKrausChannel Γ X) Y)
    (X : Matrix n n ℂ) :
    entropyKrausChannel Γ X = entropyKrausChannel (fun a => entropyKrausDual S (Γ a)) X := by
  let s : Matrix n n ℂ := S
  let t : Matrix n n ℂ := ↑S⁻¹
  have hst : s * t = 1 := S.val_inv
  have hts : t * s = 1 := S.inv_val
  let W := entropyKrausChannel Γ X -
    entropyKrausChannel (fun a => entropyKrausDual S (Γ a)) X
  have hk (Y : Matrix n n ℂ) : entropyKrausKMS s W Y = 0 := by
    have hh := (hKMS X Y).symm.trans (entropyKrausChannel_kms_dual S hS Γ X Y)
    change (entropyKrausKMS s (entropyKrausChannel Γ X) Y) =
      entropyKrausKMS s (entropyKrausChannel (fun a => entropyKrausDual S (Γ a)) X) Y at hh
    simpa only [W, entropyKrausKMS, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.trace_sub, sub_eq_zero] using hh
  have hh := hk (t * W * t)
  change (Wᴴ * s * (t * W * t) * s).trace = 0 at hh
  have hcancel : Wᴴ * s * (t * W * t) * s = Wᴴ * W := by
    calc
      _ = Wᴴ * (s * t) * W * (t * s) := by simp only [mul_assoc]
      _ = _ := by rw [hst, hts, mul_one, mul_one]
  rw [hcancel] at hh
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hh)

/-- In particular, the dual Kraus list is unital whenever the original KMS-symmetric
list is unital, with no additional number-of-Kraus cost. -/
theorem entropyKrausDual_complete_of_kms_symmetric (S : (Matrix n n ℂ)ˣ)
    (hS : ((S : Matrix n n ℂ)).IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      entropyKrausKMS (S : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
        entropyKrausKMS (S : Matrix n n ℂ) (entropyKrausChannel Γ X) Y)
    (hunital : (∑ a, (Γ a)ᴴ * Γ a) = 1) :
    (∑ a, (entropyKrausDual S (Γ a))ᴴ * entropyKrausDual S (Γ a)) = 1 := by
  have h := entropyKrausChannel_eq_dual_of_kms_symmetric S hS Γ hKMS (1 : Matrix n n ℂ)
  simpa only [entropyKrausChannel, mul_one, hunital] using h.symm

/-- The two components of a dressed Kraus map, when undoing the fourth-root transform. -/
def entropyKrausPlus (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (A + B)

/-- The imaginary component, with `1/(2i) = -i/2`. -/
def entropyKrausMinus (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I / 2 : ℂ) • (A - B)

omit [Fintype n] [DecidableEq n] in
theorem entropyKrausPlus_isHermitian (A : Matrix n n ℂ) :
    (entropyKrausPlus A Aᴴ).IsHermitian := by
  unfold Matrix.IsHermitian entropyKrausPlus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm Aᴴ]
  congr 1
  simp

omit [Fintype n] [DecidableEq n] in
theorem entropyKrausMinus_isHermitian (A : Matrix n n ℂ) :
    (entropyKrausMinus A Aᴴ).IsHermitian := by
  unfold Matrix.IsHermitian entropyKrausMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    ← neg_sub A Aᴴ, smul_neg, ← neg_smul]
  congr 1
  simp [neg_div]

/-- The symmetric real combination of the HS list, when dressed on the left,
is the real combination of the original and KMS-dual lists. -/
theorem entropyKrausConjugate_plus_dressed (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : Matrix n n ℂ) :
    let A := entropyKrausConjugate R Γᴴ
    entropyKrausConjugate R (entropyKrausPlus A Aᴴ) =
      entropyKrausPlus (entropyKrausDual (R * R) Γ) Γ := by
  dsimp only
  have hdist (A B : Matrix n n ℂ) :
      entropyKrausConjugate R (entropyKrausPlus A B) =
        entropyKrausPlus (entropyKrausConjugate R A) (entropyKrausConjugate R B) := by
    simp only [entropyKrausPlus, entropyKrausConjugate, Matrix.mul_smul, smul_mul_assoc,
      Matrix.mul_add, Matrix.add_mul]
  rw [hdist, entropyKrausConjugate_adjoint_back R hR, entropyKrausConjugate_twice,
    entropyKrausDual]

/-- The skew combination of the HS list, when dressed on the left,
is the imaginary combination of the original and KMS-dual lists. -/
theorem entropyKrausConjugate_minus_dressed (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : Matrix n n ℂ) :
    let A := entropyKrausConjugate R Γᴴ
    entropyKrausConjugate R (entropyKrausMinus A Aᴴ) =
      entropyKrausMinus (entropyKrausDual (R * R) Γ) Γ := by
  dsimp only
  have hdist (A B : Matrix n n ℂ) :
      entropyKrausConjugate R (entropyKrausMinus A B) =
        entropyKrausMinus (entropyKrausConjugate R A) (entropyKrausConjugate R B) := by
    simp only [entropyKrausMinus, entropyKrausConjugate, Matrix.mul_smul, smul_mul_assoc,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hdist, entropyKrausConjugate_adjoint_back R hR, entropyKrausConjugate_twice,
    entropyKrausDual]

private theorem entropyKraus_pair_complete (A B : Matrix n n ℂ) :
    (entropyKrausPlus A B)ᴴ * entropyKrausPlus A B +
      (entropyKrausMinus A B)ᴴ * entropyKrausMinus A B =
      (1 / 2 : ℂ) • (Aᴴ * A + Bᴴ * B) := by
  have h₁ : star (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by
    change (starRingEnd ℂ) (1 / 2) * (1 / 2) = 1 / 4
    rw [map_div₀, map_one, map_ofNat]
    norm_num
  have h₂ : star (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = 1 / 4 := by
    change (starRingEnd ℂ) (-Complex.I / 2) * (-Complex.I / 2) = 1 / 4
    simp only [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    calc
      _ = - (Complex.I * Complex.I) / 4 := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg]
  unfold entropyKrausPlus entropyKrausMinus
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    smul_mul_smul_comm]
  rw [h₁, h₂, ← smul_add]
  have h : (Aᴴ + Bᴴ) * (A + B) + (Aᴴ - Bᴴ) * (A - B) =
      (Aᴴ * A + Bᴴ * B) + (Aᴴ * A + Bᴴ * B) := by noncomm_ring
  rw [h, smul_add, ← add_smul]
  congr 1
  norm_num

/-- The normalized Hermitian HS list has two matrices per original matrix. True is
the real part; false is the imaginary part. The dressing is by the fourth root R. -/
def entropyHermitianKrausList (R : (Matrix n n ℂ)ˣ)
    (Γ : ι → Matrix n n ℂ) (i : ι × Bool) : Matrix n n ℂ :=
  let A := entropyKrausConjugate R (Γ i.1)ᴴ
  if i.2 then entropyKrausPlus A Aᴴ else entropyKrausMinus A Aᴴ

omit [Fintype ι] in
theorem entropyHermitianKrausList_isHermitian (R : (Matrix n n ℂ)ˣ)
    (Γ : ι → Matrix n n ℂ) (i : ι × Bool) :
    (entropyHermitianKrausList R Γ i).IsHermitian := by
  unfold entropyHermitianKrausList
  split
  · exact entropyKrausPlus_isHermitian _
  · exact entropyKrausMinus_isHermitian _

/-- Lemma 7.2's normalized left-dressed column. KMS symmetry is explicitly the
ordinary weighted adjunction of the original unital regional channel. -/
theorem entropyHermitianKrausList_dressed_complete (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
        entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) (entropyKrausChannel Γ X) Y)
    (hunital : (∑ a, (Γ a)ᴴ * Γ a) = 1) :
    let h := fun i => entropyKrausConjugate R (entropyHermitianKrausList R Γ i)
    (∑ i, (h i)ᴴ * h i) = 1 := by
  let S := R * R
  have hS : ((S : Matrix n n ℂ)).IsHermitian := by
    unfold S Matrix.IsHermitian
    simp only [Units.val_mul, Matrix.conjTranspose_mul, hR.eq]
  have hdual := entropyKrausDual_complete_of_kms_symmetric S hS Γ hKMS hunital
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, entropyHermitianKrausList,
    ite_true, Bool.false_eq_true, ite_false]
  simp_rw [entropyKrausConjugate_plus_dressed R hR, entropyKrausConjugate_minus_dressed R hR,
    entropyKraus_pair_complete]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, hdual, hunital]
  rw [← two_smul ℂ (1 : Matrix n n ℂ), smul_smul]
  norm_num

private theorem entropyKrausConjugate_injective (R : (Matrix n n ℂ)ˣ) :
    Function.Injective (entropyKrausConjugate R) := by
  intro A B h
  exact (Units.isUnit R).mul_left_cancel ((Units.isUnit R⁻¹).mul_right_cancel h)

private theorem entropyKrausDressed_dual_adjoint (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : Matrix n n ℂ) :
    entropyKrausConjugate R (entropyKrausDual (R * R) Γ)ᴴ =
      (entropyKrausConjugate R Γᴴ)ᴴ := by
  let S := R * R
  have hS : ((S : Matrix n n ℂ)).IsHermitian := by
    unfold S Matrix.IsHermitian
    simp only [Units.val_mul, Matrix.conjTranspose_mul, hR.eq]
  apply entropyKrausConjugate_injective R
  rw [entropyKrausConjugate_twice, entropyKrausConjugate_adjoint_back R hR]
  exact entropyKrausConjugate_adjoint_back S hS Γ

/-- The regional channel transferred to Hilbert–Schmidt coordinates by the
literal fourth-root sandwich and its inverse. -/
def entropyKrausHSTransfer (R : (Matrix n n ℂ)ˣ)
    (Γ : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  r * entropyKrausChannel Γ (s * Y * s) * r

theorem entropyKrausHSTransfer_eq_sum (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian)
    (Γ : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    entropyKrausHSTransfer R Γ Y =
      ∑ a, entropyKrausConjugate R (Γ a)ᴴ * Y *
        (entropyKrausConjugate R (Γ a)ᴴ)ᴴ := by
  unfold entropyKrausHSTransfer entropyKrausChannel entropyKrausConjugate
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hR.eq, (entropyUnit_inv_isHermitian R hR).eq,
    mul_assoc]

private theorem entropyKraus_real_imag_sandwich (A Y : Matrix n n ℂ) :
    entropyKrausPlus A Aᴴ * Y * entropyKrausPlus A Aᴴ +
      entropyKrausMinus A Aᴴ * Y * entropyKrausMinus A Aᴴ =
      (1 / 2 : ℂ) • (A * Y * Aᴴ + Aᴴ * Y * A) := by
  have h₁ : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  have h₂ : (-Complex.I / 2) * (-Complex.I / 2) = -(1 / 4 : ℂ) := by
    calc
      _ = (Complex.I * Complex.I) / 4 := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_div]
  unfold entropyKrausPlus entropyKrausMinus
  simp only [smul_mul_assoc, Matrix.mul_smul, smul_smul, h₁, h₂, neg_smul, ← sub_eq_add_neg,
    ← smul_sub]
  have h : (A + Aᴴ) * Y * (A + Aᴴ) - (A - Aᴴ) * Y * (A - Aᴴ) =
      (A * Y * Aᴴ + Aᴴ * Y * A) + (A * Y * Aᴴ + Aᴴ * Y * A) := by noncomm_ring
  rw [h, smul_add, ← add_smul]
  congr 1
  norm_num

/-- Exact Hermitian Kraus realization of the self-adjoint Hilbert–Schmidt
regional channel used on the left of Eq. (7.1). -/
theorem entropyKrausHSTransfer_eq_hermitian_sandwich (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
        entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) (entropyKrausChannel Γ X) Y)
    (Y : Matrix n n ℂ) :
    entropyKrausHSTransfer R Γ Y = entropyTransportSandwich (entropyHermitianKrausList R Γ) Y := by
  let S := R * R
  have hS : ((S : Matrix n n ℂ)).IsHermitian := by
    unfold S Matrix.IsHermitian
    simp only [Units.val_mul, Matrix.conjTranspose_mul, hR.eq]
  have hdual : entropyKrausHSTransfer R Γ Y =
      entropyKrausHSTransfer R (fun a => entropyKrausDual S (Γ a)) Y := by
    dsimp only [entropyKrausHSTransfer]
    rw [entropyKrausChannel_eq_dual_of_kms_symmetric S hS Γ hKMS]
  simp only [entropyKrausHSTransfer_eq_sum R hR] at hdual
  simp only [entropyKrausDressed_dual_adjoint R hR, Matrix.conjTranspose_conjTranspose, S] at hdual
  rw [entropyKrausHSTransfer_eq_sum R hR]
  simp only [entropyTransportSandwich, Fintype.sum_prod_type, Fintype.sum_bool,
    entropyHermitianKrausList, ite_true, Bool.false_eq_true, ite_false,
    entropyKraus_real_imag_sandwich, ← Finset.smul_sum, Finset.sum_add_distrib, ← hdual]
  rw [← two_smul ℂ, smul_smul]
  norm_num

/-- Lemma 7.2's dimension-free square-sum bound for the actual modularly weighted
commutators of the Hermitianized channel. -/
theorem entropyKraus_weighted_column_bound (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
        entropyKrausKMS ((R * R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) (entropyKrausChannel Γ X) Y)
    (hunital : (∑ a, (Γ a)ᴴ * Γ a) = 1) (Y : Matrix n n ℂ) :
    (∑ i, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R Γ i) Y)) ≤
      4 * entropyTransportHSquared Y := by
  convert (entropyTransport_sum_hsquared_sub_le_four
    (fun i => entropyKrausConjugate R (entropyHermitianKrausList R Γ i))
    (entropyHermitianKrausList_dressed_complete R hR Γ hKMS hunital) Y) using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold entropyWeightedComm entropyKrausConjugate
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.eq,
    (entropyUnit_inv_isHermitian R hR).eq, (entropyHermitianKrausList_isHermitian R Γ i).eq,
    mul_assoc (↑R⁻¹ : Matrix n n ℂ)]

variable [Nonempty n]

/-- The unit whose value is the actual positive Gibbs fourth root. -/
def entropyGibbsFourthUnit (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (Matrix n n ℂ)ˣ :=
  (gibbsFourthRoot_posDef Q hQ).isUnit.unit

@[simp] theorem entropyGibbsFourthUnit_val (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (entropyGibbsFourthUnit Q hQ : Matrix n n ℂ) = gibbsFourthRoot Q hQ :=
  (gibbsFourthRoot_posDef Q hQ).isUnit.unit_spec

private theorem entropyKrausKMS_gibbsFourthUnit (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (X Y : Matrix n n ℂ) :
    entropyKrausKMS
      ((entropyGibbsFourthUnit Q hQ * entropyGibbsFourthUnit Q hQ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) X Y = kmsPairing Q hQ X Y := by
  rw [entropyKrausKMS, Units.val_mul, entropyGibbsFourthUnit_val, gibbsFourthRoot_mul_self]
  rfl

/-- The exact regional-channel form of Eq. (7.1), using the Gibbs state rather
than an abstract weighted pairing. The finite Kraus list is an input; its local
construction and approximation are logically separate. -/
theorem entropyKrausHSTransfer_gibbs_commutator_eq_sum_pairs
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      kmsPairing Q hQ X (entropyKrausChannel Γ Y) =
        kmsPairing Q hQ (entropyKrausChannel Γ X) Y)
    (m Y : Matrix n n ℂ) :
    let R := entropyGibbsFourthUnit Q hQ
    let H := entropyHermitianKrausList R Γ
    entropyKrausHSTransfer R Γ (entropyTransportMultiplier m Y) -
      entropyTransportMultiplier m (entropyKrausHSTransfer R Γ Y) =
        ∑ a, (H a * Y * entropyTransportPartner m (H a) -
          entropyTransportPartner m (H a) * Y * H a) := by
  dsimp only
  let R := entropyGibbsFourthUnit Q hQ
  have hR : ((R : Matrix n n ℂ)).IsHermitian := by
    rw [show (R : Matrix n n ℂ) = gibbsFourthRoot Q hQ from entropyGibbsFourthUnit_val Q hQ]
    exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have h (A : Matrix n n ℂ) :
      entropyKrausHSTransfer R Γ A = entropyTransportSandwich (entropyHermitianKrausList R Γ) A :=
    entropyKrausHSTransfer_eq_hermitian_sandwich R hR Γ (by
      intro X Y
      simpa only [R, entropyKrausKMS_gibbsFourthUnit] using hKMS X Y) A
  change entropyKrausHSTransfer R Γ (entropyTransportMultiplier m Y) -
      entropyTransportMultiplier m (entropyKrausHSTransfer R Γ Y) = _
  rw [h, h, entropyTransport_commutator_eq_sum_pairs]

/-- Lemma 7.2's actual Gibbs weighted-column norm bound, for an explicitly
specified unital KMS-symmetric finite Kraus channel. -/
theorem entropyKraus_gibbs_weighted_column_bound
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (Γ : ι → Matrix n n ℂ)
    (hKMS : ∀ X Y : Matrix n n ℂ,
      kmsPairing Q hQ X (entropyKrausChannel Γ Y) =
        kmsPairing Q hQ (entropyKrausChannel Γ X) Y)
    (hunital : (∑ a, (Γ a)ᴴ * Γ a) = 1) (Y : Matrix n n ℂ) :
    let R := entropyGibbsFourthUnit Q hQ
    (∑ i, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R Γ i) Y)) ≤
      4 * entropyTransportHSquared Y := by
  let R := entropyGibbsFourthUnit Q hQ
  have hR : ((R : Matrix n n ℂ)).IsHermitian := by
    rw [show (R : Matrix n n ℂ) = gibbsFourthRoot Q hQ from entropyGibbsFourthUnit_val Q hQ]
    exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  exact entropyKraus_weighted_column_bound R hR Γ (by
    intro X Z
    simpa only [R, entropyKrausKMS_gibbsFourthUnit] using hKMS X Z) hunital Y

end TFIMCKG
