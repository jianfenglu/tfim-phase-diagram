module

public import TFIMCKG.EntropyKrausDressing
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basis

/-! The finite Choi--Kraus construction for the regional observable maps. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The block Choi matrix, with the input index first and output index second. -/
def entropyChoi (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  Matrix.of (fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2)

/-- Reading each row of a Choi Gram factor as a matrix yields a Kraus list,
in the Heisenberg orientation corresponding to `entropyKrausChannel`. -/
def entropyChoiKraus (B : Matrix (n × n) (n × n) ℂ) (k : n × n) :
    Matrix n n ℂ :=
  Matrix.of (fun i a => B k (i, a))

omit [DecidableEq n] in
private theorem entropyKrausChannel_add {ι : Type*} [Fintype ι] (Γ : ι → Matrix n n ℂ)
    (A B : Matrix n n ℂ) :
    entropyKrausChannel Γ (A + B) = entropyKrausChannel Γ A + entropyKrausChannel Γ B := by
  simp only [entropyKrausChannel, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem entropyKrausChannel_smul {ι : Type*} [Fintype ι] (Γ : ι → Matrix n n ℂ)
    (c : ℂ) (A : Matrix n n ℂ) :
    entropyKrausChannel Γ (c • A) = c • entropyKrausChannel Γ A := by
  simp only [entropyKrausChannel, Matrix.mul_smul, smul_mul_assoc, Finset.smul_sum]

private def entropyKrausLinearMap {ι : Type*} [Fintype ι] (Γ : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := entropyKrausChannel Γ
  map_add' := entropyKrausChannel_add Γ
  map_smul' := entropyKrausChannel_smul Γ

private theorem entropyGram_single_entry (G : Matrix n n ℂ) (i j a b : n) :
    (Gᴴ * Matrix.single i j (1 : ℂ) * G) a b =
      (starRingEnd ℂ) (G i a) * G j b := by
  rw [mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul, Matrix.conjTranspose_apply]
    rfl
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne (c := (1 : ℂ)) i j k b hk G, mul_zero]
  · simp

/-- The Gram factor of the literal Choi matrix gives a finite Kraus representation
on every input, not merely on its matrix units. -/
theorem entropyChoi_gram_yields_kraus
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (B : Matrix (n × n) (n × n) ℂ) (hB : entropyChoi Φ = Bᴴ * B)
    (A : Matrix n n ℂ) :
    Φ A = entropyKrausChannel (entropyChoiKraus B) A := by
  let Ψ := entropyKrausLinearMap (entropyChoiKraus B)
  have hunit (i j : n) : Φ (Matrix.single i j 1) = Ψ (Matrix.single i j 1) := by
    ext a b
    have h := congrArg (fun C : Matrix (n × n) (n × n) ℂ => C (i, a) (j, b)) hB
    change Φ (Matrix.single i j 1) a b = (Bᴴ * B) (i, a) (j, b) at h
    rw [h, Matrix.mul_apply]
    change _ = (∑ k, (entropyChoiKraus B k)ᴴ * Matrix.single i j (1 : ℂ) *
      entropyChoiKraus B k) a b
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [entropyGram_single_entry, Matrix.conjTranspose_apply]
    rfl
  have hlin : Φ = Ψ := by
    ext A : 1
    rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hs : A i j • Matrix.single i j (1 : ℂ) = Matrix.single i j (A i j) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [← hs, map_smul, map_smul, hunit]
  exact congrArg (fun L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ => L A) hlin

/-- A canonical list of at most `card n ^ 2` Kraus matrices read from the positive
square root of the Choi matrix. It is a channel representation when Choi is positive. -/
def entropyCanonicalKraus (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (k : n × n) :
    Matrix n n ℂ :=
  entropyChoiKraus (CFC.sqrt (entropyChoi Φ)) k

theorem entropyChoi_posSemidef_canonical_kraus
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : (entropyChoi Φ).PosSemidef) (A : Matrix n n ℂ) :
    Φ A = entropyKrausChannel (entropyCanonicalKraus Φ) A := by
  let B := CFC.sqrt (entropyChoi Φ)
  have hB : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (entropyChoi Φ))).isHermitian.eq
  have hgram : entropyChoi Φ = Bᴴ * B := by
    rw [hB]
    exact (CFC.sqrt_mul_sqrt_self (entropyChoi Φ) hΦ.nonneg).symm
  exact entropyChoi_gram_yields_kraus Φ B hgram A

/-- A positive semidefinite Choi matrix yields a finite list with at most
`card n ^ 2` Kraus matrices. No unitality or KMS symmetry is used here. -/
theorem entropyChoi_posSemidef_yields_kraus
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : (entropyChoi Φ).PosSemidef) :
    ∃ Γ : n × n → Matrix n n ℂ, ∀ A, Φ A = entropyKrausChannel Γ A :=
  ⟨entropyCanonicalKraus Φ, entropyChoi_posSemidef_canonical_kraus Φ hΦ⟩

private def entropyChoiFlatten (C : CStarMatrix n n (Matrix n n ℂ)) :
    Matrix (n × n) (n × n) ℂ :=
  Matrix.of (fun i j => C i.1 j.1 i.2 j.2)

private def entropyChoiUnflatten (C : Matrix (n × n) (n × n) ℂ) :
    CStarMatrix n n (Matrix n n ℂ) :=
  CStarMatrix.ofMatrix (Matrix.of (fun i j => Matrix.of (fun a b => C (i, a) (j, b))))

omit [Fintype n] [DecidableEq n] in
private theorem entropyChoiFlatten_injective :
    Function.Injective (entropyChoiFlatten (n := n)) := by
  intro A B h
  apply CStarMatrix.ext
  intro i j
  ext a b
  exact congrArg (fun C : Matrix (n × n) (n × n) ℂ => C (i, a) (j, b)) h

omit [DecidableEq n] in
private theorem entropyChoiFlatten_mul (A B : CStarMatrix n n (Matrix n n ℂ)) :
    entropyChoiFlatten (A * B) = entropyChoiFlatten A * entropyChoiFlatten B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (∑ k, A i k * B k j) a b =
    (entropyChoiFlatten A * entropyChoiFlatten B) (i, a) (j, b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, entropyChoiFlatten,
    Matrix.of_apply]

omit [Fintype n] [DecidableEq n] in
private theorem entropyChoiFlatten_star (A : CStarMatrix n n (Matrix n n ℂ)) :
    entropyChoiFlatten (star A) = (entropyChoiFlatten A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

private def entropyMatrixUnitBlock : CStarMatrix n n (Matrix n n ℂ) :=
  CStarMatrix.ofMatrix (Matrix.of (fun i j => Matrix.single i j 1))

private theorem entropyMatrixUnitBlock_nonneg [Nonempty n] :
    0 ≤ (entropyMatrixUnitBlock : CStarMatrix n n (Matrix n n ℂ)) := by
  let i₀ : n := Classical.choice inferInstance
  let B : Matrix (n × n) (n × n) ℂ := Matrix.of (fun p q =>
    (if p = (i₀, i₀) then (if q.1 = q.2 then 1 else 0) else 0 : ℂ))
  have hB : entropyChoiFlatten (entropyMatrixUnitBlock : CStarMatrix n n (Matrix n n ℂ)) =
      Bᴴ * B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change Matrix.single i j (1 : ℂ) a b = (Bᴴ * B) (i, a) (j, b)
    rw [Matrix.mul_apply, Finset.sum_eq_single (i₀, i₀)]
    · by_cases hi : i = a <;> by_cases hj : j = b <;>
        simp [B, Matrix.single, Matrix.conjTranspose_apply, hi, hj]
    · intro k _ hk
      simp [B, Matrix.conjTranspose_apply, hk]
    · simp
  have heq : (entropyMatrixUnitBlock : CStarMatrix n n (Matrix n n ℂ)) =
      star (entropyChoiUnflatten B) * entropyChoiUnflatten B := by
    apply entropyChoiFlatten_injective
    rw [entropyChoiFlatten_mul, entropyChoiFlatten_star, hB]
    rfl
  rw [heq]
  exact star_mul_self_nonneg _

private theorem entropyChoiFlatten_posSemidef {C : CStarMatrix n n (Matrix n n ℂ)}
    (hC : 0 ≤ C) : (entropyChoiFlatten C).PosSemidef := by
  refine AddSubmonoid.closure_induction
    (motive := fun A _ => (entropyChoiFlatten A).PosSemidef) ?_ ?_ ?_
    (StarOrderedRing.nonneg_iff.mp hC)
  · intro A hA
    obtain ⟨B, rfl⟩ := hA
    rw [entropyChoiFlatten_mul, entropyChoiFlatten_star]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact Matrix.PosSemidef.zero
  · intro A B _ _ hA hB
    exact hA.add hB

/-- The matrix Choi positivity instance of complete positivity: apply the amplified
map to the positive matrix-unit block, then flatten the block indices. -/
theorem entropyChoi_posSemidef_of_cp
    (Φ : Matrix n n ℂ →CP Matrix n n ℂ) :
    (entropyChoi Φ.toLinearMap).PosSemidef := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    have hz : entropyChoi Φ.toLinearMap = 0 := by
      ext ⟨i, _⟩ _
      exact isEmptyElim i
    rw [hz]
    exact Matrix.PosSemidef.zero
  | inr hn =>
    have h := Φ.map_cstarMatrix_nonneg entropyMatrixUnitBlock entropyMatrixUnitBlock_nonneg
    exact entropyChoiFlatten_posSemidef h

/-- The canonical list itself represents the channel and is literally normalized
when the input completely positive map is unital. -/
theorem entropyCanonicalKraus_of_unital_cp
    (Φ : Matrix n n ℂ →CP Matrix n n ℂ) (hunital : Φ 1 = 1) :
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    (∀ A, Φ A = entropyKrausChannel Γ A) ∧ (∑ a, (Γ a)ᴴ * Γ a) = 1 := by
  dsimp only
  have hΓ (A : Matrix n n ℂ) : Φ A = entropyKrausChannel
      (entropyCanonicalKraus Φ.toLinearMap) A :=
    entropyChoi_posSemidef_canonical_kraus Φ.toLinearMap (entropyChoi_posSemidef_of_cp Φ) A
  refine ⟨hΓ, ?_⟩
  have h := (hΓ 1).symm.trans hunital
  simpa only [entropyKrausChannel, mul_one] using h

/-- A finite-dimensional completely positive unital observable channel has a finite,
literally normalized Kraus list of at most `card n ^ 2` members. -/
theorem entropyKraus_of_unital_cp
    (Φ : Matrix n n ℂ →CP Matrix n n ℂ) (hunital : Φ 1 = 1) :
    ∃ Γ : n × n → Matrix n n ℂ,
      (∀ A, Φ A = entropyKrausChannel Γ A) ∧ (∑ a, (Γ a)ᴴ * Γ a) = 1 :=
  ⟨entropyCanonicalKraus Φ.toLinearMap, entropyCanonicalKraus_of_unital_cp Φ hunital⟩

/-- The algebraic norm bound in Appendix A Lemma 7.2 for any actual unital
completely positive Gibbs-KMS-symmetric regional channel, without assuming
any Kraus representation or its completeness. -/
theorem entropyCanonicalKraus_gibbs_weighted_column_bound [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (Φ : Matrix n n ℂ →CP Matrix n n ℂ)
    (hunital : Φ 1 = 1)
    (hKMS : ∀ X Y : Matrix n n ℂ, kmsPairing Q hQ X (Φ Y) = kmsPairing Q hQ (Φ X) Y)
    (Y : Matrix n n ℂ) :
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit Q hQ
    (∑ i, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R Γ i) Y)) ≤
      4 * entropyTransportHSquared Y := by
  have h := entropyCanonicalKraus_of_unital_cp Φ hunital
  dsimp only at h
  exact entropyKraus_gibbs_weighted_column_bound Q hQ _
    (by intro X Z; rw [← h.1 Z, ← h.1 X]; exact hKMS X Z) h.2 Y

end TFIMCKG
