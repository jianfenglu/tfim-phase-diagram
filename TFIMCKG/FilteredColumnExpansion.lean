module
public import TFIMCKG.FilteredShellMoment
public import Mathlib.Analysis.PSeries

/-! Moment bounds for a full finite shell expansion. Constants do not
depend on the number of shells or Kraus components. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem entropyModularFilter_sum [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    {s : Type*} (I : Finset s) (V : s→Matrix n n ℂ) (t : ℝ) :
    entropyModularFilter H (∑ k∈I,V k) t=∑ k∈I,entropyModularFilter H (V k) t := by
  have had (A : s→Matrix n n ℂ) : entropyColumnAd Q (∑ k∈I,A k)=∑ k∈I,entropyColumnAd Q (A k) := by
    simp [entropyColumnAd,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib]
  simp only [entropyModularFilter_eq,entropyBareFilter,had,Finset.smul_sum,← Finset.sum_add_distrib]
  simp only [heisenbergTime,Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι] in
theorem regionalKrausColumn_sum {s : Type*} (I : Finset s) (A : s→ι→Matrix n n ℂ) :
    regionalKrausColumn (fun j => ∑ k∈I,A k j)=∑ k∈I,regionalKrausColumn (A k) := by
  ext ⟨j,i⟩ f; simp [regionalKrausColumn,Matrix.sum_apply]

/-- Finite-shell version of the entropy modular propagation estimate. It
accepts every exactly local decomposition of the physical input, with an
explicit ℓ¹ shell moment of order p+4. -/
theorem tfim_filtered_expansion_power_uniform (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ)
      {s : Type} (I : Finset s) (ℓ : s→ℕ) (A : s→ι→SpinCutMatrix (Site L)),
      (∀ k j,A k j∈spinCutAlgebra ((spinLightConeBall b x (ℓ k)) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (∑ k∈I,A k j) t)‖ ≤
        C*(1+|t|)^p*(∑ k∈I,(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖) := by
  obtain ⟨C,hC,h⟩ := tfim_filtered_shell_power_uniform.{uR} K g p
  refine ⟨C,hC,?_⟩
  intro ι _ _ L b x r s I ℓ A hA t S H E
  choose P hP using fun k => h L b x (ℓ k) r (A k) (hA k) t
  refine ⟨fun j=>∑ k∈I,P k j,?_⟩
  let V (k : s) j := E.symm (P k j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-entropyModularFilter H (A k j) t
  have er j : E.symm ((∑ k∈I,P k j) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (∑ k∈I,A k j) t=∑ k∈I,V k j := by
    let T := spinEmbedInterior S
    have hl : E.symm ((∑ k∈I,P k j) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) = ∑ k∈I,T (P k j) :=
      map_sum T _ _
    rw [hl,entropyModularFilter_sum,← Finset.sum_sub_distrib]; rfl
  simp_rw [er]
  rw [regionalKrausColumn_sum]
  calc
    _ ≤ (1+(r:ℝ))^p*(∑ k∈I,‖regionalKrausColumn (V k)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ k∈I,(1+(r:ℝ))^p*‖regionalKrausColumn (V k)‖ := Finset.mul_sum ..
    _ ≤ ∑ k∈I,C*(1+|t|)^p*(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖ := Finset.sum_le_sum fun k _ => hP k
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_filtered_expansion_power (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ)
      {s : Type} (I : Finset s) (ℓ : s→ℕ) (A : s→ι→SpinCutMatrix (Site L)),
      (∀ k j,A k j∈spinCutAlgebra ((spinLightConeBall b x (ℓ k)) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (∑ k∈I,A k j) t)‖ ≤
        C*(1+|t|)^p*(∑ k∈I,(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖) := by
  obtain ⟨C,hC,h⟩ := tfim_filtered_expansion_power_uniform K g p
  exact ⟨C,hC,h (ι:=ι)⟩

/-- An exactly global ball exists on every finite system carrying an
anchor site, with no assumption on wrapping. -/
theorem spinLightConeBall_finishes {L : ℕ} (b : Boundary) (x : Site L) :
    ∃ N : ℕ, 0<N ∧ spinLightConeBall b x N=Finset.univ := by
  let d := (tfimCutGraph L b).dist x
  let N := Finset.univ.sup d
  refine ⟨N+1,Nat.succ_pos _,Finset.eq_univ_of_forall ?_⟩
  intro y
  apply (mem_spinLightConeBall_iff_dist b x y (N+1)).mpr
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=d) (Finset.mem_univ y))

/-- Quantitative physical locality certificate: norm plus one concrete local
approximant at each radius, rather than an infimum over abstract subspaces. -/
def PhysicalColumnMoment {L : ℕ} (b : Boundary) (x : Site L) (p : ℕ)
    (A : ι→SpinCutMatrix (Site L)) (D : ℝ) : Prop :=
  ‖regionalKrausColumn A‖≤D ∧ ∀ r : ℕ, ∃ P : ι→SpinCutMatrix (Site L),
    (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => P j-A j)‖≤D


/-- The global part of the filtered column moment uses the fourth shell
moment alone; adding the pth weight is harmless. -/
theorem tfim_filtered_expansion_norm (K g : ℝ) (p : ℕ) (L : ℕ) (b : Boundary) (x : Site L)
    {s : Type} (I : Finset s) (ℓ : s→ℕ) (A : s→ι→SpinCutMatrix (Site L))
    (hA : ∀ k j,A k j∈spinCutAlgebra ((spinLightConeBall b x (ℓ k)) : Set _)) (t : ℝ) :
    ‖regionalKrausColumn (fun j => entropyModularFilter (hamiltonian_isHermitian L b K g) (∑ k∈I,A k j) t)‖ ≤
      (1+2025*(max |K| |g|)^2)*∑ k∈I,(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖ := by
  obtain ⟨_,_,h⟩ := tfim_filtered_physical_shell (ι:=ι) K g
  let M := max |K| |g|
  let H := hamiltonian_isHermitian L b K g
  let F k j := entropyModularFilter H (A k j) t
  have hf k : ‖regionalKrausColumn (F k)‖ ≤ (1+2025*M^2)*(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖ := by
    apply (h L b x (ℓ k) (ℓ k+3) (by omega) (A k) (hA k) t).1.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (filtered_shell_growth_le (M:=M) b x (ℓ k)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (ℓ k)]) (by omega)
  simp_rw [entropyModularFilter_sum]
  rw [regionalKrausColumn_sum]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact (hf k).trans_eq (by ring)

end TFIMCKG
