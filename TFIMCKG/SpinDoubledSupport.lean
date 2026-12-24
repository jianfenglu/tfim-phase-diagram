module

public import TFIMCKG.SpinCutSupport
public import TFIMCKG.GaussianParentGram
public import TFIMCKG.OrderedWitnessGibbs
public import TFIMCKG.SpinCutNorms
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Exact doubled support of spatially cut CKG dynamics

For each pair of exterior configurations, consider the subspace spanned by
matrix units with those fixed exterior row and column spins. The real-time
filtered jumps, loss terms, gain and Gibbs similarity all preserve these
subspaces. Hence the actual cut parent, in the project's Euclidean
column-first vectorization, has no matrix entries between exterior sectors. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem agree_refl (S : Set ι) (s : SpinConfig ι) : agreeOffRegion S s s := fun _ _ => rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem agree_symm {S : Set ι} {r s : SpinConfig ι} (h : agreeOffRegion S r s) :
    agreeOffRegion S s r := fun i hi => (h i hi).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem agree_trans {S : Set ι} {r s t : SpinConfig ι}
    (h : agreeOffRegion S r s) (g : agreeOffRegion S s t) :
    agreeOffRegion S r t := fun i hi => (h i hi).trans (g i hi)

private def spinBlockAlg (S : Set ι) : Subalgebra ℂ (SpinCutMatrix ι) where
  carrier := {A | ∀ r s, ¬agreeOffRegion S r s → A r s = 0}
  mul_mem' := by
    intro A B ha hb r s hrs
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : agreeOffRegion S r k
    · rw [hb k s (fun hp => hrs (agree_trans h hp)), mul_zero]
    · rw [ha r k h, zero_mul]
  add_mem' := by intro A B ha hb r s h; simp [Matrix.add_apply, ha _ _ h, hb _ _ h]
  algebraMap_mem' := by
    intro c r s hrs
    have hne : r ≠ s := fun he => hrs (he ▸ agree_refl S r)
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hne]
  zero_mem' := by simp
  one_mem' := by
    intro r s hrs
    have hne : r ≠ s := fun he => hrs (he ▸ agree_refl S r)
    simp [hne]

private theorem spinCut_le_block (S : Set ι) : spinCutAlgebra S ≤ spinBlockAlg S := by
  apply Algebra.adjoin_le
  rintro A ⟨x, hx, rfl | rfl⟩ r s hrs
  · have hne : r ≠ flip x s := by
      intro he
      apply hrs
      intro i hi
      rw [he, flip_apply_ne (show i ≠ x from fun h => hi (h.symm ▸ hx))]
    simp [pauliX, hne]
  · have hne : r ≠ s := fun he => hrs (he ▸ agree_refl S r)
    simp [pauliZ, hne]

private theorem block_star {S : Set ι} {A : SpinCutMatrix ι} (h : A ∈ spinBlockAlg S) :
    Aᴴ ∈ spinBlockAlg S := by
  intro r s hrs
  simp [Matrix.conjTranspose_apply, h s r (fun ha => hrs (agree_symm ha))]

private theorem block_exp {S : Set ι} {A : SpinCutMatrix ι} (h : A ∈ spinBlockAlg S) :
    NormedSpace.exp A ∈ spinBlockAlg S :=
  NormedSpace.exp_mem (s := spinBlockAlg S) (R := ℂ) (spinBlockAlg S).toSubmodule.closed_of_finiteDimensional h

private theorem block_time {S : Set ι} {H A : SpinCutMatrix ι} (hH : H ∈ spinBlockAlg S)
    (hA : A ∈ spinBlockAlg S) (t : ℝ) : heisenbergTime H A t ∈ spinBlockAlg S :=
  (spinBlockAlg S).mul_mem ((spinBlockAlg S).mul_mem
    (block_exp ((spinBlockAlg S).smul_mem hH _)) hA) (block_exp ((spinBlockAlg S).smul_mem hH _))

private theorem sector_integral (V : Submodule ℂ (SpinCutMatrix ι)) (f : ℝ → SpinCutMatrix ι)
    (hf : ∀ s, f s ∈ V) : (∫ t, f t) ∈ V := by
  let P := V.restrictScalars ℝ
  let g : ℝ → P := fun t => ⟨f t, hf t⟩
  have he : (∫ t, f t) = P.subtypeₗᵢ (∫ t, g t) := P.subtypeₗᵢ.integral_comp_comm g
  rw [he]
  exact (∫ t, g t).property

private def spinMatrixSector (S : Set ι) (r₀ s₀ : SpinConfig ι) : Submodule ℂ (SpinCutMatrix ι) where
  carrier := {Y | ∀ r s, ¬(agreeOffRegion S r r₀ ∧ agreeOffRegion S s s₀) → Y r s = 0}
  add_mem' := by intro A B ha hb r s h; simp [Matrix.add_apply, ha _ _ h, hb _ _ h]
  smul_mem' := by intro c A ha r s h; simp [Matrix.smul_apply, ha _ _ h]
  zero_mem' := by simp

private theorem sector_left {S : Set ι} {r₀ s₀ : SpinConfig ι} {A Y : SpinCutMatrix ι}
    (hA : A ∈ spinBlockAlg S) (hY : Y ∈ spinMatrixSector S r₀ s₀) :
    A * Y ∈ spinMatrixSector S r₀ s₀ := by
  intro r s h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hp : agreeOffRegion S r k
  · rw [hY k s (fun hh => h ⟨agree_trans hp hh.1, hh.2⟩), mul_zero]
  · rw [hA r k hp, zero_mul]

private theorem sector_right {S : Set ι} {r₀ s₀ : SpinConfig ι} {A Y : SpinCutMatrix ι}
    (hY : Y ∈ spinMatrixSector S r₀ s₀) (hA : A ∈ spinBlockAlg S) :
    Y * A ∈ spinMatrixSector S r₀ s₀ := by
  intro r s h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hp : agreeOffRegion S k s
  · rw [hY r k (fun hh => h ⟨hh.1, agree_trans (agree_symm hp) hh.2⟩), zero_mul]
  · rw [hA k s hp, mul_zero]

omit [DecidableEq ι] in
private theorem sector_equiv_symm_mem (E : SpinCutMatrix ι ≃ₗ[ℂ] SpinCutMatrix ι)
    (P : Submodule ℂ (SpinCutMatrix ι)) (hE : ∀ X ∈ P, E X ∈ P) {Y} (hY : Y ∈ P) :
    E.symm Y ∈ P := by
  have he : P.map E.toLinearMap = P :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hE) (E.finrank_map_eq P)
  obtain ⟨X, hX, hd⟩ := (show Y ∈ P.map E.toLinearMap by rw [he]; exact hY)
  change E X = Y at hd
  rw [← hd, E.symm_apply_apply]
  exact hX

private theorem neg_doubledGenerator_mem_sector {κ : Type*} [Fintype κ]
    {S : Set ι} {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) (hcut : Q ∈ spinCutAlgebra S)
    (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) (hpc : ∀ i, p i ∈ spinCutAlgebra S)
    {r₀ s₀ : SpinConfig ι} {Y : SpinCutMatrix ι} (hY : Y ∈ spinMatrixSector S r₀ s₀) :
    -(gaussianDoubledGenerator hQ p Y) ∈ spinMatrixSector S r₀ s₀ := by
  let V := spinMatrixSector S r₀ s₀
  let U := spinBlockAlg S
  let R := gibbsFourthRoot Q hQ
  have hq : Q ∈ U := spinCut_le_block _ hcut
  have hR : R ∈ U := by
    unfold R gibbsFourthRoot gibbsWeight
    apply (U.toSubmodule.restrictScalars ℝ).smul_mem
    exact block_exp (U.neg_mem ((U.toSubmodule.restrictScalars ℝ).smul_mem _ hq))
  have hsand {X : SpinCutMatrix ι} (hx : X ∈ V) : kmsSandwich Q hQ X ∈ V :=
    sector_right (sector_left hR hx) hR
  let A := (kmsSandwichEquiv Q hQ).symm Y
  have hA : A ∈ V := sector_equiv_symm_mem _ V
    (fun X h => by rw [kmsSandwichEquiv_apply]; exact hsand h) hY
  have hrepr : kmsSandwich Q hQ A = Y := by
    rw [← kmsSandwichEquiv_apply, LinearEquiv.apply_symm_apply]
  have hJ (i : κ) (z : ℝ) : gaussianJump Q (p i) z ∈ U :=
    spinCut_le_block _ (gaussianJump_mem_spinCutAlgebra S hcut (hpc i) z)
  have hT : gaussianRateOperator Q p ∈ U := by
    apply U.sum_mem
    intro i _
    apply sector_integral U.toSubmodule
    intro z
    exact (U.toSubmodule.restrictScalars ℝ).smul_mem _
      (U.mul_mem (block_star (hJ i z)) (hJ i z))
  have hM : (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q (gaussianRateOperator Q p) v) ∈ U := by
    apply sector_integral U.toSubmodule
    intro v
    exact (U.toSubmodule.restrictScalars ℝ).smul_mem _ (block_time hq hT v)
  have hgain : gaussianObservableGain Q p A ∈ V := by
    apply V.sum_mem
    intro i _
    apply sector_integral V
    intro z
    exact (V.restrictScalars ℝ).smul_mem _ (sector_right (sector_left (block_star (hJ i z)) hA) (hJ i z))
  have he := neg_gaussianDoubledGenerator_eq_losses_sub_gain hQ p hp A
  dsimp only at he
  rw [hrepr] at he
  rw [he]
  exact V.sub_mem (V.add_mem (sector_left hM hY) (sector_right hY hM)) (hsand hgain)

/-- The exact matrix of the negative doubled generator of a Hamiltonian and
proposals supported inside a set cannot alter either exterior spin index.
The column-first vectorization is accounted for explicitly. -/
theorem doubledSupportedIn_neg_gaussianVectorGenerator {κ : Type*} [Fintype κ]
    {S : Set ι} {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) (hcut : Q ∈ spinCutAlgebra S)
    (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) (hpc : ∀ i, p i ∈ spinCutAlgebra S) :
    doubledSupportedIn S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (-gaussianVectorGenerator hQ p).toContinuousLinearMap) := by
  let T := (-gaussianVectorGenerator hQ p).toContinuousLinearMap
  let M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T
  intro u v huv
  let E := Matrix.single v.2 v.1 (1 : ℂ)
  have hE : E ∈ spinMatrixSector S v.2 v.1 := by
    intro i j hij
    by_cases h : i = v.2
    · have hh : j ≠ v.1 := fun hj => hij ⟨h ▸ agree_refl S _, hj ▸ agree_refl S _⟩
      simp [E, Matrix.single, Ne.symm hh]
    · simp [E, Matrix.single, Ne.symm h]
  have hvec : gaussianVectorizeEquiv (SpinConfig ι) E = WithLp.toLp 2 (Pi.single v 1) := by
    apply WithLp.ofLp_injective
    funext j
    change E j.2 j.1 = (Pi.single v (1 : ℂ) : DoubledSpin ι → ℂ) j
    by_cases h : j = v
    · subst j; simp [E]
    · rw [Pi.single_eq_of_ne h]
      by_cases h₂ : j.2 = v.2
      · have h₁ : j.1 ≠ v.1 := fun hh => h (Prod.ext hh h₂)
        simp [E, Matrix.single, Ne.symm h₁]
      · simp [E, Matrix.single, Ne.symm h₂]
  have happ : M *ᵥ Pi.single v (1 : ℂ) =
      WithLp.ofLp (gaussianVectorizeEquiv (SpinConfig ι) (-(gaussianDoubledGenerator hQ p E))) := by
    rw [← Matrix.ofLp_toEuclideanCLM (A := M) (x := WithLp.toLp 2 (Pi.single v 1))]
    rw [show Matrix.toEuclideanCLM (𝕜 := ℂ) M = T from StarAlgEquiv.apply_symm_apply _ _, ← hvec]
    change WithLp.ofLp (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv (SpinConfig ι) E))) = _
    rw [gaussianVectorGenerator_vec, map_neg]
  rw [Matrix.mulVec_single_one] at happ
  have hv := congrFun happ u
  change M u v = (-(gaussianDoubledGenerator hQ p E)) u.2 u.1 at hv
  rw [show ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    (-gaussianVectorGenerator hQ p).toContinuousLinearMap) u v = M u v from rfl, hv]
  exact neg_doubledGenerator_mem_sector hQ hcut p hp hpc hE _ _ (fun h => huv ⟨h.2, h.1⟩)

/-- Reindex both matrix indices by the same pair swap: column-first CKG
coordinates become row-first ordered-witness coordinates. -/
def orderedPairSwap :
    Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ ≃⋆ₐ[ℂ] Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm (SpinConfig ι) (SpinConfig ι)) with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem orderedPairSwap_apply (M : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ)
    (u v : DoubledSpin ι) : orderedPairSwap M u v = M (u.2,u.1) (v.2,v.1) := rfl

/-- Swapping the two computational indices does not change doubled support. -/
theorem doubledSupportedIn_orderedPairSwap {S : Set ι} {M : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ}
    (h : doubledSupportedIn S M) : doubledSupportedIn S (orderedPairSwap M) :=
  fun u v huv => h (u.2,u.1) (v.2,v.1) (fun hp => huv ⟨hp.2, hp.1⟩)

open scoped Matrix.Norms.L2Operator in
/-- Pair reindexing preserves the spectral norm, also for cut errors. -/
@[simp] theorem norm_orderedPairSwap (M : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) :
    ‖orderedPairSwap M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map orderedPairSwap orderedPairSwap.injective M

/-- Matrix of the true negative vectorized CKG generator in the row-first
index convention of `orderedGibbsVector`. -/
def orderedGaussianParentMatrix {κ : Type*} [Fintype κ] {Q : SpinCutMatrix ι}
    (hQ : Q.IsHermitian) (p : κ → SpinCutMatrix ι) :
    Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ :=
  orderedPairSwap ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    (-gaussianVectorGenerator hQ p).toContinuousLinearMap)

theorem orderedGaussianParentMatrix_supported {κ : Type*} [Fintype κ]
    {S : Set ι} {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) (hcut : Q ∈ spinCutAlgebra S)
    (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) (hpc : ∀ i, p i ∈ spinCutAlgebra S) :
    doubledSupportedIn S (orderedGaussianParentMatrix hQ p) :=
  doubledSupportedIn_orderedPairSwap (doubledSupportedIn_neg_gaussianVectorGenerator hQ hcut p hp hpc)

/-- The witness vector is in the kernel of every full-Hamiltonian summand.
No reality assumption on the Gibbs matrix is required for the switch between
the two index conventions. -/
theorem orderedGaussianParentMatrix_gibbs_null {κ : Type*} [Fintype κ] {Q : SpinCutMatrix ι}
    (hQ : Q.IsHermitian) (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (orderedGaussianParentMatrix hQ p) (orderedGibbsVector Q hQ) = 0 := by
  let T := (-gaussianVectorGenerator hQ p).toContinuousLinearMap
  let M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T
  let v := gaussianVectorizeEquiv (SpinConfig ι) (gibbsSqrt Q hQ)
  have hn : Matrix.toEuclideanCLM (𝕜 := ℂ) M v = 0 := by
    rw [show Matrix.toEuclideanCLM (𝕜 := ℂ) M = T from StarAlgEquiv.apply_symm_apply _ _]
    change -(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv _ (gibbsSqrt Q hQ))) = 0
    rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt hQ p hp, map_zero, neg_zero]
  apply WithLp.ofLp_injective
  funext u
  have h := congrFun (congrArg WithLp.ofLp hn) (u.2,u.1)
  rw [Matrix.ofLp_toEuclideanCLM] at h ⊢
  change (∑ j : DoubledSpin ι, M (u.2,u.1) j * gibbsSqrt Q hQ j.2 j.1) = 0 at h
  change (∑ j : DoubledSpin ι, M (u.2,u.1) (j.2,j.1) * gibbsSqrt Q hQ j.1 j.2) = 0
  have he := (Equiv.prodComm (SpinConfig ι) (SpinConfig ι)).sum_comp
    (fun j => M (u.2,u.1) j * gibbsSqrt Q hQ j.2 j.1)
  exact he.trans h

/-- The cut summand at an individual physical Pauli site is exactly supported
in its specified region on both computational-spin indices. -/
theorem tfim_orderedCutParent_supported (L : ℕ) (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (x : Site L) (hx : x ∈ S) :
    doubledSupportedIn (S : Set (Site L))
      (orderedGaussianParentMatrix (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
        (fun a : Fin 3 => pauliProposals L (x,a))) := by
  apply orderedGaussianParentMatrix_supported _ (spinInterior_mem _ _ _ _)
    _ (fun a => pauliProposals_isHermitian L (x,a))
  intro a
  fin_cases a
  · exact pauliX_mem_spinCutAlgebra hx
  · exact pauliY_mem_spinCutAlgebra hx
  · exact pauliZ_mem_spinCutAlgebra hx

end TFIMCKG
