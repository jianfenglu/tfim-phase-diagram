module
public import TFIMCKG.FilteredDressing
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! From exponential fixed-time light cones to arbitrarily high polynomial
locality moments with *polynomial*, not exponential, growth in modular time. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fsPowerExp (p : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, (1+(k:ℝ))^p*Real.exp (-(k:ℝ)/4)≤D := by
  let a := (1/4:ℝ)
  let f (k : ℕ) := (k:ℝ)^p*Real.exp (-a*(k:ℝ))
  have h : Summable f := Real.summable_pow_mul_exp_neg_nat_mul p (by norm_num : (0:ℝ)<1/4)
  have h0 (k : ℕ) : 0≤f k := by dsimp [f]; positivity
  refine ⟨Real.exp a*∑' k,f k, mul_nonneg (Real.exp_pos _).le (tsum_nonneg h0),?_⟩
  intro k
  have hh : f (k+1)≤∑' j,f j := by simpa using h.sum_le_tsum ({k+1} : Finset ℕ) (fun j _=>h0 j)
  calc
    _ = Real.exp a*f (k+1) := by
      dsimp only [f]; push_cast; rw [add_comm (k:ℝ) 1,← mul_left_comm,← Real.exp_add]
      congr 2; dsimp [a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

/-- A cone with exponential tail has polynomial p-moment growing at most
as the pth power of the physical time and core radius. Handles the radii
too small for a propagation cut by using the trivial approximation. -/
theorem filtered_cone_power_bound (p : ℕ) {C v : ℝ} (hC : 0≤C) (hv : 0≤v) :
    ∃ K : ℝ, 0≤K ∧ ∀ (ℓ r : ℕ) (t : ℝ),
      (1+(r:ℝ))^p*(if ℓ+2<r then min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) else 1) ≤
        K*(1+(ℓ:ℝ))^p*(1+|t|)^p := by
  obtain ⟨D,hD,hd⟩ := fsPowerExp p
  let B := (13+2*v)^p
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B+C*D,by positivity,?_⟩
  intro ℓ r t
  have hn : 0≤(ℓ:ℝ) := Nat.cast_nonneg _
  have ht : 0≤|t| := abs_nonneg _
  have hx : 1≤(1+(ℓ:ℝ))^p := one_le_pow₀ (by linarith)
  have hu : 1≤(1+|t|)^p := one_le_pow₀ (by linarith)
  by_cases h : (r:ℝ)≤4*((ℓ:ℝ)+3+v*(|t|/2))
  · have hl : 1+(r:ℝ) ≤ (13+2*v)*(1+(ℓ:ℝ))*(1+|t|) := by
      have h₁ := mul_nonneg hn ht
      have h₂ := mul_nonneg hv hn
      have h₃ := mul_nonneg hv ht
      have h₄ := mul_nonneg h₂ ht
      nlinarith
    have hp := pow_le_pow_left₀ (by positivity : 0≤1+(r:ℝ)) hl p
    have hcoef : (if ℓ+2<r then min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) else 1) ≤ 1 := by
      split <;> simp
    apply (mul_le_of_le_one_right (by positivity) hcoef).trans
    simp only [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hC hD)) (by positivity)) (by positivity))
  · have hv' := mul_nonneg hv ht
    have hr : ℓ+2<r := by exact_mod_cast (show (ℓ:ℝ)+2<(r:ℝ) by linarith)
    rw [ite_eq_left hr]
    have he : Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))≤Real.exp (-(r:ℝ)/4) := by
      apply Real.exp_le_exp.mpr; linarith
    calc
      _ ≤ (1+(r:ℝ))^p*(C*Real.exp (-(r:ℝ)/4)) := mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left he hC)) (by positivity)
      _ = C*((1+(r:ℝ))^p*Real.exp (-(r:ℝ)/4)) := by ring
      _ ≤ C*D := mul_le_mul_of_nonneg_left (hd r) hC
      _ ≤ (B+C*D)*(1+(ℓ:ℝ))^p*(1+|t|)^p := by
        have h₁ := le_mul_of_one_le_right (by positivity : 0≤B+C*D) hx
        have h₂ := le_mul_of_one_le_right (by positivity : 0≤(B+C*D)*(1+(ℓ:ℝ))^p) hu
        linarith

theorem filtered_shell_growth_le {L : ℕ} (b : Boundary) (x : Site L) (ℓ : ℕ) {M : ℝ} :
    (1+25*((spinLightConeBall b x (ℓ+1)).card:ℝ)*((spinLightConeBall b x ℓ).card:ℝ)*M^2) ≤
      (1+2025*M^2)*(1+(ℓ:ℝ))^4 := by
  have h (k : ℕ) : ((spinLightConeBall b x k).card:ℝ)≤(2*(k:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x k
  have h₁ : ((spinLightConeBall b x (ℓ+1)).card:ℝ) ≤ 9*(1+(ℓ:ℝ))^2 := by
    apply (h (ℓ+1)).trans; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) ℓ]
  have h₂ : ((spinLightConeBall b x ℓ).card:ℝ) ≤ 9*(1+(ℓ:ℝ))^2 := by
    apply (h ℓ).trans; nlinarith [Nat.cast_nonneg (α:=ℝ) ℓ]
  have hh := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have hpos : 1≤(1+(ℓ:ℝ))^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ])
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg M)]

/-- A strict shell contribution to M_p with the full time normalization:
the cost scales like (1+ℓ)^(p+4) times the *collective* norm. -/
theorem tfim_filtered_shell_power_uniform (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ)
      (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤
        C*(1+|t|)^p*(1+(ℓ:ℝ))^(p+4)*‖regionalKrausColumn A‖ := by
  obtain ⟨C,hC,hl⟩ := tfim_filtered_physical_shell_uniform.{uR} K g
  let M := max |K| |g|
  let v := 1+20*M*Real.exp 1
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hv : 0≤v := by dsimp [v]; positivity
  obtain ⟨D,hD,hcone⟩ := filtered_cone_power_bound p hC hv
  refine ⟨(1+2025*M^2)*D,by positivity,?_⟩
  intro ι _ _ L b x ℓ r A hA t S H E
  let G := 1+25*((spinLightConeBall b x (ℓ+1)).card:ℝ)*((spinLightConeBall b x ℓ).card:ℝ)*M^2
  let X j := entropyModularFilter H (A j) t
  let N := ‖regionalKrausColumn A‖
  let F := if ℓ+2<r then min 1 (C*Real.exp (-(r:ℝ)/2+(ℓ:ℝ)+3+v*(|t|/2))) else 1
  have hh : ∃ P : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-X j)‖ ≤ G*N*F := by
    by_cases hr : ℓ+2<r
    · simpa only [F,ite_eq_left hr] using (hl L b x ℓ r hr A hA t).2
    · refine ⟨fun _ => 0,?_⟩
      have hzero j : E.symm ((0 : SpinCutMatrix S) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-X j= -X j := by
        rw [Matrix.zero_kronecker,map_zero,zero_sub]
      simp_rw [hzero]
      change ‖-(regionalKrausColumn X)‖≤G*N*F
      rw [norm_neg,show F=1 from ite_eq_right hr,mul_one]
      exact (hl L b x ℓ (ℓ+3) (by omega) A hA t).1
  obtain ⟨P,hP⟩ := hh
  refine ⟨P,(mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_⟩
  have hh := hcone ℓ r t
  have hG : 0≤G := by dsimp only [G]; positivity
  calc
    _ = G*N*((1+(r:ℝ))^p*F) := by ring
    _ ≤ G*N*(D*(1+(ℓ:ℝ))^p*(1+|t|)^p) := mul_le_mul_of_nonneg_left hh (mul_nonneg hG (norm_nonneg _))
    _ ≤ ((1+2025*M^2)*(1+(ℓ:ℝ))^4)*N*(D*(1+(ℓ:ℝ))^p*(1+|t|)^p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (filtered_shell_growth_le b x ℓ) (norm_nonneg _)
    _ = _ := by rw [pow_add]; dsimp only [N]; ring

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_filtered_shell_power (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ r : ℕ)
      (A : ι→SpinCutMatrix (Site L)), (∀ j,A j∈spinCutAlgebra ((spinLightConeBall b x ℓ) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (A j) t)‖ ≤
        C*(1+|t|)^p*(1+(ℓ:ℝ))^(p+4)*‖regionalKrausColumn A‖ := by
  obtain ⟨C,hC,h⟩ := tfim_filtered_shell_power_uniform K g p
  exact ⟨C,hC,h (ι:=ι)⟩

end TFIMCKG
