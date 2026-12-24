module
public import TFIMCKG.QuantumEntropyDPI
public import TFIMCKG.ClassicalZEntropy

/-! The sum of the exact, one-spin dephasing losses dominates global
dephasing entropy.  Successive conditional chain rules telescope. Individual
losses decrease under earlier pinchings by the finite-matrix DPI. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem faithfulDensity_eq_of_matrix_eq {ρ σ : FaithfulDensityMatrix n}
    (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ; cases σ; congr

private theorem pinch_trace_to_commutant (U : Matrix n n ℂ) (hs : Uᴴ=U) (hU : U*U=1)
    (ρ : FaithfulDensityMatrix n) (B : Matrix n n ℂ) (hB : Commute U B) :
    ((involutionPinchDensity U hs hU ρ).matrix*B).trace=(ρ.matrix*B).trace := by
  have hi : ((U*ρ.matrix*U)*B).trace = (ρ.matrix*B).trace := by
    calc
      _ = (U*(ρ.matrix*(U*B))).trace := by simp only [mul_assoc]
      _ = ((ρ.matrix*(U*B))*U).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [hB.eq]; simp only [mul_assoc,hU,mul_one]
  change (((1/2:ℝ) • (ρ.matrix+U*ρ.matrix*U))*B).trace=_
  rw [Matrix.smul_mul,add_mul,Matrix.trace_smul,Matrix.trace_add,hi,Complex.real_smul]
  push_cast; ring

theorem involutionPinch_entropy_chain (U : Matrix n n ℂ) (hs : Uᴴ=U) (hU : U*U=1)
    (ρ σ : FaithfulDensityMatrix n) (hσ : Commute U σ.matrix) :
    let τ := involutionPinchDensity U hs hU ρ
    umegakiEntropy ρ σ = umegakiEntropy ρ τ+umegakiEntropy τ σ := by
  let τ := involutionPinchDensity U hs hU ρ
  change umegakiEntropy ρ σ = umegakiEntropy ρ τ+umegakiEntropy τ σ
  have h₁ := pinch_trace_to_commutant U hs hU ρ _
    ((hσ.symm.cfc_real Real.log).symm)
  have h₂ := pinch_trace_to_commutant U hs hU ρ _
    (((involutionPinch_commute U hs hU ρ).symm.cfc_real Real.log).symm)
  change (τ.matrix*matrixLog σ.matrix σ.posDef).trace=(ρ.matrix*matrixLog σ.matrix σ.posDef).trace at h₁
  change (τ.matrix*matrixLog τ.matrix τ.posDef).trace=(ρ.matrix*matrixLog τ.matrix τ.posDef).trace at h₂
  simp only [umegakiEntropy,mul_sub,Matrix.trace_sub,Complex.sub_re,h₁,h₂]
  ring

theorem involutionPinch_entropy_dpi (U : Matrix n n ℂ) (hs : Uᴴ=U) (hU : U*U=1)
    (ρ σ : FaithfulDensityMatrix n) :
    umegakiEntropy (involutionPinchDensity U hs hU ρ) (involutionPinchDensity U hs hU σ)
    ≤ umegakiEntropy ρ σ := by
  let c : ℝ := Real.sqrt (1/2)
  have hc : c*c=1/2 := Real.mul_self_sqrt (by norm_num)
  let Γ : Bool → Matrix n n ℂ := fun i => c • (if i then U else 1)
  have hnorm : ∑ i, (Γ i)ᴴ*Γ i=1 := by
    simp [Γ,smul_smul,hc,hs,hU,←add_smul]
    norm_num
  have hout (τ : FaithfulDensityMatrix n) :
      (involutionPinchDensity U hs hU τ).matrix=entropyKrausOutput Γ τ.matrix := by
    change (1/2:ℝ) • (τ.matrix+U*τ.matrix*U)=_
    simp [entropyKrausOutput,Γ,hs,smul_smul,hc,
      smul_add,add_comm]
  exact umegakiEntropy_kraus_dpi Γ hnorm ρ σ _ _ (hout _) (hout _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev spinPinch (x : ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) :=
  involutionPinchDensity (pauliZ x) (pauliZ_conjTranspose x) (pauliZ_mul_self x) ρ

omit [DecidableEq ι] in
private theorem spin_z_diag (x : ι) :
    pauliZ x=Matrix.diagonal (fun s : SpinConfig ι => (spin (s x):ℂ)) := by
  ext i j
  by_cases h:i=j <;> simp [pauliZ,h]

theorem spinPinch_entry (x : ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) (s t : SpinConfig ι) :
    (spinPinch x ρ).matrix s t = if s x=t x then ρ.matrix s t else 0 := by
  change ((1/2:ℝ) • (ρ.matrix+pauliZ x*ρ.matrix*pauliZ x)) s t = _
  rw [spin_z_diag]
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.real_smul]
  cases h : s x <;> cases h' : t x <;> norm_num [spin] <;> ring

theorem spinPinch_commute (x y : ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) :
    spinPinch x (spinPinch y ρ)=spinPinch y (spinPinch x ρ) := by
  apply faithfulDensity_eq_of_matrix_eq
  ext s t
  simp only [spinPinch_entry]
  split_ifs <;> rfl

theorem spinPinch_full_invariant (x : ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) :
    fullPinchDensity (spinPinch x ρ)=fullPinchDensity ρ := by
  apply faithfulDensity_eq_of_matrix_eq
  change Matrix.diagonal _=Matrix.diagonal _
  congr 1
  funext s
  simp only [spinPinch_entry,ite_true]

def spinPinchList : List ι → FaithfulDensityMatrix (SpinConfig ι) → FaithfulDensityMatrix (SpinConfig ι)
  | [],ρ => ρ
  | x::l,ρ => spinPinchList l (spinPinch x ρ)

theorem spinPinchList_entry (l : List ι) (ρ : FaithfulDensityMatrix (SpinConfig ι))
    (s t : SpinConfig ι) :
    (spinPinchList l ρ).matrix s t =
    if ∀ x∈l, s x=t x then ρ.matrix s t else 0 := by
  classical
  induction l generalizing ρ with
  | nil => simp [spinPinchList]
  | cons x l ih =>
    simp only [spinPinchList,ih,spinPinch_entry,List.forall_mem_cons]
    split_ifs <;> simp_all

private theorem spinPinchList_telescope (l : List ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) :
    umegakiEntropy ρ (fullPinchDensity ρ) ≤
    (l.map (fun x => umegakiEntropy ρ (spinPinch x ρ))).sum +
    umegakiEntropy (spinPinchList l ρ) (fullPinchDensity ρ) := by
  induction l generalizing ρ with
  | nil => simp [spinPinchList]
  | cons x l ih =>
    have hs : Commute (pauliZ x) (fullPinchDensity ρ).matrix := by
      change pauliZ x*Matrix.diagonal _=Matrix.diagonal _*pauliZ x
      rw [spin_z_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      congr 1; funext s; exact mul_comm _ _
    have h := involutionPinch_entropy_chain (pauliZ x) (pauliZ_conjTranspose x) (pauliZ_mul_self x) ρ _ hs
    change umegakiEntropy ρ _=umegakiEntropy ρ (spinPinch x ρ)+umegakiEntropy (spinPinch x ρ) _ at h
    have hi := ih (spinPinch x ρ)
    rw [spinPinch_full_invariant] at hi
    have hm (y : ι) : umegakiEntropy (spinPinch x ρ) (spinPinch y (spinPinch x ρ)) ≤
        umegakiEntropy ρ (spinPinch y ρ) := by
      rw [spinPinch_commute y x]
      exact involutionPinch_entropy_dpi (pauliZ x) (pauliZ_conjTranspose x) (pauliZ_mul_self x) _ _
    have hsum : (l.map (fun y => umegakiEntropy (spinPinch x ρ) (spinPinch y (spinPinch x ρ)))).sum ≤
        (l.map (fun y => umegakiEntropy ρ (spinPinch y ρ))).sum := by
      clear h hi ih
      induction l with
      | nil => simp
      | cons y l ih' => exact add_le_add (hm y) ih'
    simp only [List.map_cons,List.sum_cons,spinPinchList]
    rw [h]
    linarith

theorem spin_fullPinch_tensorization (ρ : FaithfulDensityMatrix (SpinConfig ι)) :
    umegakiEntropy ρ (fullPinchDensity ρ) ≤ ∑ x : ι, umegakiEntropy ρ (spinPinch x ρ) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  have he : spinPinchList l ρ=fullPinchDensity ρ := by
    apply faithfulDensity_eq_of_matrix_eq
    ext s t
    rw [spinPinchList_entry]
    change (if ∀ x∈l, s x=t x then ρ.matrix s t else 0)=Matrix.diagonal _ s t
    by_cases h : s=t
    · subst t; simp
    · have hh : ¬∀ x∈l, s x=t x := fun H => h (funext (fun x => H x (by simp [l])))
      simp [hh,Matrix.diagonal_apply_ne _ h]
  have H := spinPinchList_telescope l ρ
  rw [he] at H
  simpa [l,umegakiEntropy,Finset.sum_toList] using H

theorem tfim_total_Z_entropy_lower (L : ℕ) (b : Boundary) (K : ℝ)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    2*classicalSingleFlipRate 0*umegakiEntropy ρ (fullPinchDensity ρ) ≤
    ∑ x : Site L, gaussianEntropyProduction (hamiltonian_isHermitian L b K 0) (fun _ : Unit => pauliZ x) ρ := by
  calc
    _ ≤ 2*classicalSingleFlipRate 0*(∑ x : Site L, umegakiEntropy ρ (spinPinch x ρ)) :=
      mul_le_mul_of_nonneg_left (spin_fullPinch_tensorization ρ)
        (mul_nonneg (by norm_num) (classicalSingleFlipRate_pos _).le)
    _ = _ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => tfim_single_Z_entropy_lower L b K x ρ

end TFIMCKG

