module
public import TFIMCKG.RegionalPauliTwirl

/-! Collective real-time LR localization of arbitrary strict spin columns on
both TFIM boundary geometries. The prefactor does not grow with Kraus rank. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem disjointReverseBall (L : ℕ) (b : Boundary) (x y : Site L) (ℓ : ℕ) :
    let d := (tfimCutGraph L b).dist x y
    Disjoint (spinLightConeBall b y (d-ℓ)) (spinLightConeBall b x ℓ) := by
  intro d
  apply Finset.disjoint_left.mpr
  intro z hy hx
  have h₁ := (mem_spinLightConeBall_iff_dist b _ _ _).mp hy
  have h₂ := (mem_spinLightConeBall_iff_dist b _ _ _).mp hx
  have ht := (tfimCutGraph_reachable b x z).dist_triangle_left y
  rw [SimpleGraph.dist_comm (G:=tfimCutGraph L b) (u:=z) (v:=y)] at ht
  dsimp only [d] at h₁
  omega

/-- Complete real-time cutoff for literal physical columns. One may
truncate the whole time-evolved column with a **single** collective error
bound uniform in its index set, including at fixed nonzero temperature. -/
theorem tfim_physical_column_lightCone_uniform (K g : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let Q := hamiltonian L b K g
    let v := 1+20*(max |K| |g|)*Real.exp 1
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        heisenbergTime Q (A j) t)‖ ≤
        ‖regionalKrausColumn A‖*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)) := by
  obtain ⟨D,hD,hgeom⟩ := spinGraph_exp_sum_uniform (1/2) (by norm_num)
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  let B := 2*(2+10*M)
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  intro ι _ _ L b x ℓ r hℓr A hA t S Q v E
  let w (z : Site L) := Real.exp (-(1/2:ℝ)*((tfimCutGraph L b).dist x z:ℝ))
  let f := Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)
  let X j := heisenbergTime Q (A j) t
  let N := ‖regionalKrausColumn A‖
  have hN : 0≤N := norm_nonneg _
  by_cases hre : 1≤B*D*f
  · rw [min_eq_left hre,mul_one]
    refine ⟨fun _ => 0,?_⟩
    have hz j : E.symm ((0 : SpinCutMatrix S) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) - X j = -(X j) := by
      rw [Matrix.zero_kronecker,map_zero,zero_sub]
    change ‖regionalKrausColumn (fun j => E.symm _ -X j)‖ ≤ N
    simp_rw [hz]
    change ‖-(regionalKrausColumn X)‖≤N
    rw [norm_neg]
    exact (regional_heisenbergTime_column_norm (hamiltonian_isHermitian L b K g) A t).le
  · rw [min_eq_right (le_of_not_ge hre)]
    obtain ⟨P,hP⟩ := spin_column_localize_of_pauli S X
    refine ⟨P,hP.trans ?_⟩
    have hs (z : SpinOutside S) (k : Bool) :
        ‖regionalKrausColumn (fun j => entropyColumnAd (regionalXZ z.1 k) (X j))‖ ≤ w z.1 * (B*f*N) := by
      let d := (tfimCutGraph L b).dist x z.1
      have hr : r≤d := Nat.le_of_not_gt (fun h => z.2 ((mem_spinLightConeBall_iff_dist b x z.1 r).mpr h))
      let p : Fin 3 := if k then 2 else 0
      have hp : regionalXZ z.1 k = pauliProposals L (z.1,p) := by cases k <;> rfl
      rw [hp]
      apply (tfim_column_single_tester_lightCone L b K g z.1 (d-ℓ) (by omega)
        (spinLightConeBall b x ℓ) (disjointReverseBall L b x z.1 ℓ) A hA p t).trans
      change (B*min 1 (Real.exp (-(((d-ℓ:ℕ):ℝ)-1)+v*|t|)))*N ≤ w z.1*(B*f*N)
      have hd' : (r:ℝ)≤(d:ℝ) := by exact_mod_cast hr
      have h₁ : Real.exp (-(((d-ℓ:ℕ):ℝ)-1)+v*|t|) ≤ w z.1 * f := by
        dsimp only [w,f]; rw [← Real.exp_add, Nat.cast_sub (by omega : ℓ≤d)]
        apply Real.exp_le_exp.mpr
        change -((d:ℝ)-(ℓ:ℝ)-1)+v*|t| ≤ -(1/2:ℝ)*(d:ℝ)+(-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)
        linarith
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h₁) hB) hN).trans_eq
      ring
    have hgeo : (∑ z : SpinOutside S,w z.1)≤D := by
      apply le_trans _ (hgeom L b x)
      change (∑ z : SpinOutside S,w z.1) ≤ ∑ z : Site L,w z
      rw [← Fintype.sum_subtype_add_sum_subtype (fun z => z∉S) w]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    calc
      _ ≤ ∑ z : SpinOutside S, w z.1*(B*f*N) := by
        apply Finset.sum_le_sum; intro z _
        rw [Fintype.sum_bool]
        linarith [hs z true,hs z false]
      _ = (∑ z : SpinOutside S,w z.1)*(B*f*N) := (Finset.sum_mul ..).symm
      _ ≤ D*(B*f*N) := mul_le_mul_of_nonneg_right hgeo (by have hf : 0≤f := (Real.exp_pos _).le; positivity)
      _ = N*(B*D*f) := by ring

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_physical_column_lightCone (K g : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let Q := hamiltonian L b K g
    let v := 1+20*(max |K| |g|)*Real.exp 1
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        heisenbergTime Q (A j) t)‖ ≤
        ‖regionalKrausColumn A‖*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)) := by
  obtain ⟨C,hC,h⟩ := tfim_physical_column_lightCone_uniform K g
  exact ⟨C,hC,h (ι:=ι)⟩

end TFIMCKG
