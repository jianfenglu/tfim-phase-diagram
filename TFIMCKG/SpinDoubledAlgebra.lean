module
public import TFIMCKG.SpinDoubledSupport
public import TFIMCKG.TFIMGaussianLocality

/-! # True doubled locality of the cut CKG generator
Preservation of exterior computational sectors alone cannot justify commuting
two cut gates. We prove the stronger bicommutant condition: on Hilbert–Schmidt
matrices a cut term commutes with every linear map that intertwines both left
and right multiplication by its region's entire local spin algebra.
Consequently cut terms on disjoint spatial supports actually commute.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Test superoperators centralizing both local regular actions. -/
def spinBimoduleAt (S : Set ι) (E : Module.End ℂ (SpinCutMatrix ι)) : Prop :=
  ∀ A ∈ spinCutAlgebra S, ∀ Y, E (A*Y)=A*E Y ∧ E (Y*A)=E Y*A

/-- True (bicommutant) doubled local algebra, in physical matrix coordinates. -/
def spinDoubledAlgebra (S : Set ι) : Subalgebra ℂ (Module.End ℂ (SpinCutMatrix ι)) :=
  Subalgebra.centralizer ℂ {E | spinBimoduleAt S E}

theorem spinDoubledAlgebra_mono {S T : Set ι} (hST : S ⊆ T) :
    spinDoubledAlgebra S ≤ spinDoubledAlgebra T := by
  have hmono : spinCutAlgebra S ≤ spinCutAlgebra T := by
    apply Algebra.adjoin_mono
    rintro _ ⟨i,hi,h⟩; exact ⟨i,hST hi,h⟩
  intro G hG E hE
  exact hG E (fun A hA Y => hE A (hmono hA) Y)

/-- The algebras of disjoint spatial regions commute as full superoperators. -/
theorem spinDoubledAlgebra_disjoint {S T : Set ι} (hST : Disjoint S T)
    {G H : Module.End ℂ (SpinCutMatrix ι)} (hG : G ∈ spinDoubledAlgebra S)
    (hH : H ∈ spinDoubledAlgebra T) : Commute G H := by
  have hB : spinBimoduleAt S H := by
    intro A hA Y
    have hL : spinBimoduleAt T (LinearMap.mulLeft ℂ A) := by
      intro B hB X
      change A*(B*X)=B*(A*X) ∧ A*(X*B)=(A*X)*B
      constructor
      · rw [← mul_assoc A,← mul_assoc B,(commute_of_spinCutAlgebra_disjoint hST hA hB).eq]
      · rw [mul_assoc]
    have hR : spinBimoduleAt T (LinearMap.mulRight ℂ A) := by
      intro B hB X
      change (B*X)*A=B*(X*A) ∧ (X*B)*A=(X*A)*B
      constructor
      · rw [mul_assoc]
      · rw [mul_assoc,mul_assoc,(commute_of_spinCutAlgebra_disjoint hST hA hB).eq]
    exact ⟨LinearMap.congr_fun (hH _ hL).symm Y,LinearMap.congr_fun (hH _ hR).symm Y⟩
  exact (hG _ hB).symm

private theorem cutAdjoint_mem {S : Set ι} {A : SpinCutMatrix ι} (hA : A ∈ spinCutAlgebra S) :
    Aᴴ ∈ spinCutAlgebra S := by
  refine Algebra.adjoin_induction (p := fun X _ => Xᴴ ∈ spinCutAlgebra S) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨i,hi,h|h⟩ <;> subst_vars
    · rw [pauliX_conjTranspose]; exact pauliX_mem_spinCutAlgebra hi
    · rw [pauliZ_conjTranspose]; exact pauliZ_mem_spinCutAlgebra hi
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact (spinCutAlgebra S).smul_mem (spinCutAlgebra S).one_mem _
  · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_add]; exact (spinCutAlgebra S).add_mem hX hY
  · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_mul]; exact (spinCutAlgebra S).mul_mem hY hX

private theorem cutIntegral_mem {S : Set ι} {f : ℝ → SpinCutMatrix ι} (hf : ∀ t, f t ∈ spinCutAlgebra S) :
    (∫ t : ℝ, f t) ∈ spinCutAlgebra S := by
  let V := (spinCutAlgebra S).toSubmodule.restrictScalars ℝ
  let g := fun t : ℝ => (⟨f t,hf t⟩ : V)
  have he : (∫ t : ℝ, f t) = V.subtypeₗᵢ (∫ t, g t) := V.subtypeₗᵢ.integral_comp_comm g
  rw [he]
  exact (∫ t, g t).property

/-- The original Gaussian parent of a cut Hamiltonian enjoys true doubled
locality, including the gain, both losses, and the Gibbs similarity. -/
theorem neg_gaussianDoubledGenerator_mem_local {κ : Type*} [Fintype κ] {S : Set ι}
    {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) (hcut : Q ∈ spinCutAlgebra S)
    (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) (hpc : ∀ i, p i ∈ spinCutAlgebra S) :
    -gaussianDoubledGenerator hQ p ∈ spinDoubledAlgebra S := by
  intro E hE
  change spinBimoduleAt S E at hE
  let D := spinCutAlgebra S
  let R := gibbsFourthRoot Q hQ
  have hR : R ∈ D := by
    unfold R gibbsFourthRoot gibbsWeight
    apply (D.toSubmodule.restrictScalars ℝ).smul_mem
    have hcl : IsClosed (D : Set (SpinCutMatrix ι)) := D.toSubmodule.closed_of_finiteDimensional
    apply NormedSpace.exp_mem (R:=ℂ) hcl
    exact D.neg_mem ((D.toSubmodule.restrictScalars ℝ).smul_mem _ hcut)
  have hSand (A) : E (kmsSandwich Q hQ A) = kmsSandwich Q hQ (E A) :=
    ((hE R hR (R*A)).2).trans (congrArg (·*R) (hE R hR A).1)
  have hJ (i : κ) (z : ℝ) : gaussianJump Q (p i) z ∈ D :=
    gaussianJump_mem_spinCutAlgebra S hcut (hpc i) z
  have hrate : gaussianRateOperator Q p ∈ D := by
    apply D.sum_mem; intro i _
    apply cutIntegral_mem; intro z
    exact (D.toSubmodule.restrictScalars ℝ).smul_mem _ (D.mul_mem (cutAdjoint_mem (hJ i z)) (hJ i z))
  let M := ∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q (gaussianRateOperator Q p) v
  have hM : M ∈ D := cutIntegral_mem (fun v => (D.toSubmodule.restrictScalars ℝ).smul_mem _
    (heisenbergTime_mem_spinCutAlgebra S hcut hrate v))
  have hGain (A) : E (gaussianObservableGain Q p A) = gaussianObservableGain Q p (E A) := by
    unfold gaussianObservableGain
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    let F : ℝ → SpinCutMatrix ι := fun z => gaussianWeight z • ((gaussianJump Q (p i) z)ᴴ * A * gaussianJump Q (p i) z)
    have hFi := integrable_weighted_gaussianJump hQ (p i)
      (fun J => Jᴴ*A*J) (by fun_prop)
    let e := (LinearMap.toContinuousLinearMap E).restrictScalars ℝ
    have he : (∫ z : ℝ, e (F z)) = e (∫ z, F z) := e.integral_comp_comm hFi
    change e (∫ z, F z) = _
    rw [← he]
    apply integral_congr_ae
    filter_upwards with z
    let J := gaussianJump Q (p i) z
    change e (gaussianWeight z • (Jᴴ*A*J)) = gaussianWeight z • (Jᴴ*E A*J)
    rw [map_smul]
    congr 1
    change E (Jᴴ*A*J) = Jᴴ*E A*J
    rw [(hE J (hJ i z) _).2,(hE Jᴴ (cutAdjoint_mem (hJ i z)) A).1]
  apply LinearMap.ext; intro Y
  obtain ⟨A,hA⟩ := (kmsSandwichEquiv Q hQ).surjective Y
  change kmsSandwich Q hQ A = Y at hA
  rw [← hA]
  change E (-(gaussianDoubledGenerator hQ p (kmsSandwich Q hQ A))) =
    -(gaussianDoubledGenerator hQ p (E (kmsSandwich Q hQ A)))
  rw [hSand,neg_gaussianDoubledGenerator_eq_losses_sub_gain hQ p hp A,
    neg_gaussianDoubledGenerator_eq_losses_sub_gain hQ p hp (E A)]
  change E (M*kmsSandwich Q hQ A + kmsSandwich Q hQ A*M - kmsSandwich Q hQ (gaussianObservableGain Q p A)) =
    M*kmsSandwich Q hQ (E A) + kmsSandwich Q hQ (E A)*M - kmsSandwich Q hQ (gaussianObservableGain Q p (E A))
  rw [map_sub,map_add,(hE M hM _).1,(hE M hM _).2,hSand,hSand,hGain]

/-- Disjoint cut parent terms on the actual doubled spin Hilbert space commute. -/
theorem tfimSiteCutParent_commute_of_disjoint (L : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (r s : ℕ)
    (hdis : Disjoint (spinLightConeBall b x r : Set (Site L)) (spinLightConeBall b y s : Set (Site L)))
    (hr : 0 < r) (hs : 0 < s) :
    Commute (tfimSiteCutParent L b K g x r) (tfimSiteCutParent L b K g y s) := by
  let Ball := fun (i : Site L) (n : ℕ) => spinLightConeBall b i n
  let G := fun i n => -gaussianDoubledGenerator
    (isHermitian_spinInteriorHamiltonian (bonds L b) (Ball i n) K g)
    (fun a : Fin 3 => pauliProposals L (i,a))
  have hmem (i n) (hn : 0<n) : G i n ∈ spinDoubledAlgebra (Ball i n : Set (Site L)) := by
    apply neg_gaussianDoubledGenerator_mem_local _ (spinInterior_mem _ _ _ _)
    · exact fun a => pauliProposals_isHermitian L (i,a)
    · intro a
      have hi := mem_spinLightConeBall_center b i hn
      fin_cases a
      · exact pauliX_mem_spinCutAlgebra hi
      · exact pauliY_mem_spinCutAlgebra hi
      · exact pauliZ_mem_spinCutAlgebra hi
  have hh := spinDoubledAlgebra_disjoint hdis (hmem x r hr) (hmem y s hs)
  apply ContinuousLinearMap.ext; intro v
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv _).surjective v
  have hh' := LinearMap.congr_fun hh.eq Y
  apply (congrArg (gaussianVectorizeEquiv _) hh').trans
  rfl
end TFIMCKG
