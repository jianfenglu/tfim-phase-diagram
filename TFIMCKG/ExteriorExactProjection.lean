module
public import TFIMCKG.ExteriorFreeEnergyRelease
public import TFIMCKG.CompressedInformationProjection

/-! The abstract compressed information projection is exactly the physical
same-exterior Gibbs tilt in the tensor coordinates of Theorem 4.1. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Kronecker

variable {s i o : Type*} [Fintype s] [DecidableEq s]
  [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]

theorem exteriorPartialTrace_hermitian {A : Matrix (i×o) (i×o) ℂ} (hA : A.IsHermitian) :
    (exteriorPartialTrace A).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply,exteriorPartialTrace_entries,exteriorPartialTrace_entries,star_sum]
  exact Finset.sum_congr rfl fun j _=>hA.apply _ _

theorem exterior_commutes_full_iff (A : Matrix (i×o) (i×o) ℂ) :
    (∀X : Matrix i i ℂ,Commute A (physicalIdleEmbedding X)) ↔
    ∃ V : Matrix o o ℂ,A=(1:Matrix i i ℂ)⊗ₖV := by
  constructor
  · intro h
    have hz : cutHSNorm (A-exteriorAverage A)≤0 := by
      have hh := exteriorAverage_weighted_error A (1:Matrix (i×o) (i×o) ℂ) (b:=0)
        (fun X _=>by rw [(h X).eq,sub_self,zero_mul];exact (by open scoped Matrix.Norms.Frobenius in
          change ‖(0:Matrix (i×o) (i×o) ℂ)‖≤0;simp)) (1:Matrix i i ℂ) (by simp)
      simpa only [map_one,mul_one,mul_zero] using hh
    have he : A=exteriorAverage A := by
      apply sub_eq_zero.mp
      have hn := le_antisymm hz (cutHSNorm_nonneg _)
      open scoped Matrix.Norms.Frobenius in exact norm_eq_zero.mp hn
    refine ⟨(Fintype.card i:ℝ)⁻¹ • exteriorPartialTrace A,he.trans ?_⟩
    rw [exteriorAverage,Matrix.kronecker_smul]
  · rintro ⟨V,rfl⟩ X
    change ((1:Matrix i i ℂ)⊗ₖV)*(X⊗ₖ(1:Matrix o o ℂ))=
      (X⊗ₖ(1:Matrix o o ℂ))*((1:Matrix i i ℂ)⊗ₖV)
    simp only [←Matrix.mul_kronecker_mul,one_mul,mul_one]

theorem exterior_tensorRight_hermitian {V : Matrix o o ℂ}
    (hV : ((1:Matrix i i ℂ)⊗ₖV).IsHermitian) : V.IsHermitian := by
  have H := hV.eq
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] at H
  ext a b
  let j : i := Classical.choice inferInstance
  have h := congrArg (fun A : Matrix (i×o) (i×o) ℂ=>A (j,a) (j,b)) H
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul] using h

theorem exterior_compressed_same_iff (B : Finset s) (A : Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ) :
    compressedExterior B B A ↔ ∃ V : Matrix o o ℂ,A=(1:SpinCutMatrix B)⊗ₖV := by
  rw [←exterior_commutes_full_iff]
  constructor
  · intro h X
    exact h X (spinEmbedInterior_mem B X)
  · intro h X _
    exact h X

theorem exterior_compressed_moments_iff (B : Finset s) (r γ : FaithfulDensityMatrix (SpinConfig B×o)) :
    compressedMomentsMatch B B r γ ↔ exteriorPartialTrace γ.matrix=exteriorPartialTrace r.matrix := by
  constructor
  · intro hm
    let D := exteriorPartialTrace r.matrix-exteriorPartialTrace γ.matrix
    have hD : D.IsHermitian :=
      (exteriorPartialTrace_hermitian r.posDef.isHermitian).sub (exteriorPartialTrace_hermitian γ.posDef.isHermitian)
    let V := (1:SpinCutMatrix B)⊗ₖD
    have hV : V.IsHermitian := by
      unfold V
      rw [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hD.eq]
    have hComm : compressedExterior B B V :=
      (exterior_compressed_same_iff B V).mpr ⟨D,rfl⟩
    have hh := hm V hV hComm
    have hsq : ((D*D).trace).re=0 := by
      unfold V at hh
      rw [sub_mul,Matrix.trace_sub,exteriorPartialTrace_trace_pair,exteriorPartialTrace_trace_pair] at hh
      simpa only [D,sub_mul,Matrix.trace_sub] using hh
    have hzero : gaussianHSNormSq D=0 := by
      have h := congrArg Complex.re (trace_conjTranspose_mul_eq_gaussianHSNormSq D)
      rw [hD.eq,Complex.ofReal_re,hsq] at h
      exact h.symm
    exact (sub_eq_zero.mp ((gaussianHSNormSq_eq_zero_iff D).mp hzero)).symm
  · intro hm V _ hV
    obtain ⟨D,rfl⟩ := (exterior_compressed_same_iff B V).mp hV
    rw [sub_mul,Matrix.trace_sub,exteriorPartialTrace_trace_pair,exteriorPartialTrace_trace_pair,hm,sub_self,Complex.zero_re]

theorem exterior_information_projection_faithful (B : Finset s)
    (r : FaithfulDensityMatrix (SpinConfig B×o)) {Q : Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ}
    (hQ : Q.IsHermitian) :
    ∃ V : Matrix o o ℂ,∃ hV : ((1:SpinCutMatrix B)⊗ₖV).IsHermitian,
      let γ := gibbsDensity (Q+((1:SpinCutMatrix B)⊗ₖV)) (hQ.add hV)
      let σ := gibbsDensity Q hQ
      exteriorPartialTrace γ.matrix=exteriorPartialTrace r.matrix ∧
      ∀ τ : FaithfulDensityMatrix (SpinConfig B×o), exteriorPartialTrace τ.matrix=exteriorPartialTrace r.matrix →
        umegakiEntropy τ σ-umegakiEntropy γ σ=umegakiEntropy τ γ ∧
        umegakiEntropy γ σ≤umegakiEntropy τ σ ∧
        (umegakiEntropy γ σ=umegakiEntropy τ σ ↔ γ.matrix=τ.matrix) := by
  obtain ⟨W,hW,hWext,hproj⟩ := compressedExterior_information_projection B B r hQ
  obtain ⟨V,rfl⟩ := (exterior_compressed_same_iff B W).mp hWext
  refine ⟨V,hW,(exterior_compressed_moments_iff B r _).mp hproj.1,?_⟩
  intro τ hm
  exact hproj.2 τ ((exterior_compressed_moments_iff B r τ).mpr hm)

end TFIMCKG
