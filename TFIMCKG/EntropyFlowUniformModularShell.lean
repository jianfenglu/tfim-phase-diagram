module
public import TFIMCKG.FilteredShellMoment
import all TFIMCKG.TFIMColumnLightCone
import all TFIMCKG.RegionalModularFilter

/-! Uniform-in-coupling actual signed modular filter on a full physical column. The large-time growth remains polynomial after summing the original LR shell weights. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra Kronecker BigOperators

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_column_lightCone (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ), max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let Q := hamiltonian L b K g
    let v := 1+20*M*Real.exp 1
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        heisenbergTime Q (A j) t)‖ ≤
        ‖regionalKrausColumn A‖*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)) := by
  obtain ⟨D,hD,hgeom⟩ := spinGraph_exp_sum_uniform (1/2) (by norm_num)
  let B := 2*(2+10*M)
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  intro K g hKg ι _ _ L b x ℓ r hℓr A hA t S Q v E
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
      let m := max |K| |g|
      let v₀ := 1+20*m*Real.exp 1
      have hm : 0≤m := (abs_nonneg K).trans (le_max_left _ _)
      have hv : v₀≤v := by
        change 1+20*m*Real.exp 1≤1+20*M*Real.exp 1
        gcongr
      have hB' : 2*(2+10*m)≤B := by unfold B; gcongr
      change (2*(2+10*m)*min 1 (Real.exp (-(((d-ℓ:ℕ):ℝ)-1)+v₀*|t|)))*N ≤ w z.1*(B*f*N)
      have hd' : (r:ℝ)≤(d:ℝ) := by exact_mod_cast hr
      have h₁ : Real.exp (-(((d-ℓ:ℕ):ℝ)-1)+v₀*|t|) ≤ w z.1 * f := by
        dsimp only [w,f]; rw [← Real.exp_add, Nat.cast_sub (by omega : ℓ≤d)]
        apply Real.exp_le_exp.mpr
        change -((d:ℝ)-(ℓ:ℝ)-1)+v₀*|t| ≤ -(1/2:ℝ)*(d:ℝ)+(-(r:ℝ)/2+(ℓ:ℝ)+1+v*|t|)
        linarith only [hd',mul_le_mul_of_nonneg_right hv (abs_nonneg t)]
      have hmin : 0≤min 1 (Real.exp (-(((d-ℓ:ℕ):ℝ)-1)+v₀*|t|)) :=
        le_min zero_le_one (Real.exp_pos _).le
      apply (mul_le_mul_of_nonneg_right (mul_le_mul hB' ((min_le_right _ _).trans h₁) hmin hB) hN).trans_eq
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

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_physical_shell (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ), ℓ+2<r →
    ∀ (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let m := max |K| |g|
    let v := 1+20*M*Real.exp 1
    let B := spinLightConeBall b x
    let U := (1+25*((B (ℓ+1)).card:ℝ)*((B ℓ).card:ℝ)*m^2)*‖regionalKrausColumn A‖
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ‖regionalKrausColumn (fun j => entropyModularFilter H (A j) t)‖ ≤ U ∧
    ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤ U*min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) := by
  obtain ⟨C,hC,hl⟩ := entropyFlow_uniform_modular_column_lightCone.{uR} M hM
  refine ⟨C,hC,?_⟩
  intro K g hKg ι _ _ L b x ℓ r hr A hA t S H m v B U E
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
    dsimp only [U,m,B]; ring
  simp only [entropyModularFilter_eq]
  constructor
  · rw [regional_heisenbergTime_column_norm H]; exact hF₀
  · obtain ⟨P,hP⟩ := hl K g hKg L b x (ℓ+2) r hr F hbF (-t/2)
    refine ⟨P,hP.trans ?_⟩
    have ht : |-t/2|=|t|/2 := by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hE : -(r:ℝ)/2+((ℓ+2:ℕ):ℝ)+1+v*|-t/2|= -(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2) := by rw [ht]; push_cast; ring
    rw [hE]
    exact mul_le_mul_of_nonneg_right hF₀ (le_min (by norm_num) (mul_nonneg hC (Real.exp_pos _).le))

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_shell_power (M : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ)
      (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤
        C*(1+|t|)^p*(1+(ℓ:ℝ))^(p+4)*‖regionalKrausColumn A‖ := by
  obtain ⟨C,hC,hl⟩ := entropyFlow_uniform_modular_physical_shell.{uR} M hM
  let v := 1+20*M*Real.exp 1
  have hv : 0≤v := by dsimp [v]; positivity
  obtain ⟨D,hD,hcone⟩ := filtered_cone_power_bound p hC hv
  refine ⟨(1+2025*M^2)*D,by positivity,?_⟩
  intro K g hKg ι _ _ L b x ℓ r A hA t S H E
  let m := max |K| |g|
  have hm : 0≤m := (abs_nonneg K).trans (le_max_left _ _)
  let G := 1+25*((spinLightConeBall b x (ℓ+1)).card:ℝ)*((spinLightConeBall b x ℓ).card:ℝ)*m^2
  let X j := entropyModularFilter H (A j) t
  let N := ‖regionalKrausColumn A‖
  let F := if ℓ+2<r then min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) else 1
  have hh : ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-X j)‖ ≤ G*N*F := by
    by_cases hr : ℓ+2<r
    · simpa only [F,ite_eq_left hr] using (hl K g hKg L b x ℓ r hr A hA t).2
    · refine ⟨fun _ => 0,?_⟩
      have hzero j : E.symm ((0 : SpinCutMatrix S) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-X j= -X j := by
        rw [Matrix.zero_kronecker,map_zero,zero_sub]
      simp_rw [hzero]
      change ‖-(regionalKrausColumn X)‖≤G*N*F
      rw [norm_neg,show F=1 from ite_eq_right hr,mul_one]
      exact (hl K g hKg L b x ℓ (ℓ+3) (by omega) A hA t).1
  obtain ⟨P,hP⟩ := hh
  refine ⟨P,(mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_⟩
  have hh := hcone ℓ r t
  have hG : 0≤G := by dsimp only [G]; positivity
  calc
    _ = G*N*((1+(r:ℝ))^p*F) := by ring
    _ ≤ G*N*(D*(1+(ℓ:ℝ))^p*(1+|t|)^p) := mul_le_mul_of_nonneg_left hh (mul_nonneg hG (norm_nonneg _))
    _ ≤ ((1+2025*M^2)*(1+(ℓ:ℝ))^4)*N*(D*(1+(ℓ:ℝ))^p*(1+|t|)^p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine mul_le_mul_of_nonneg_right ((filtered_shell_growth_le (M:=m) b x ℓ).trans ?_) (norm_nonneg _)
      gcongr
    _ = _ := by rw [pow_add]; dsimp only [N]; ring

end TFIMCKG
