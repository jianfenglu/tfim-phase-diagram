module
public import TFIMCKG.ClassicalQuantumMLSI
public import TFIMCKG.ClassicalHeatBathGap

/-! The local Z-rate cap in the structural transfer is inessential for
nonempty lattices: a fixed one-site magnetization tilt gives a universal upper
bound on any classical heat-bath MLSI rate. Thus the full noncommutative and
classical finite-volume MLSI rates are comparable, not only in the small-rate
regime. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators

theorem classicalSingleFlipRate_zero_explicit :
    classicalSingleFlipRate 0 = Real.exp (-1/4) / Real.sqrt 2 := by
  have hp := Real.pi_pos
  have hq : 0 < (2/Real.pi:ℝ) := by positivity
  have h : ((2/Real.pi:ℝ)^(1/4:ℝ))^2=Real.sqrt (2/Real.pi) := by
    rw [←Real.rpow_two,←Real.rpow_mul hq.le,Real.sqrt_eq_rpow]
    congr 1; norm_num
  change (Real.rpow (2/Real.pi) (1/4))^2=Real.sqrt (2/Real.pi) at h
  rw [classicalSingleFlipRate_eq,gaussianNormalization,mul_pow,div_pow,h,
    Real.sq_sqrt (by positivity : 0≤2*Real.pi),Real.sq_sqrt hp.le,Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
  norm_num
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hp),ne_of_gt hp]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem classical_spin_mean {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L) :
    ∑ s : ClassicalConfiguration L,classicalGibbsProb b K s*spin (s x)=0 := by
  have h:=gibbsState_trace_pauliZ_zero L b K 0 x
  have he : pauliZ x=Matrix.diagonal (fun s => (spin (s x):ℂ)) := by
    ext i j; by_cases h:i=j <;> simp [pauliZ,h]
  rw [classical_gibbs_diag,he,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal] at h
  exact_mod_cast h

theorem classical_heatBath_MLSI_rate_bounded :
    ∃ B > (0:ℝ), ∀ (L : ℕ) (b : Boundary) (K α : ℝ), 0<L →
    HasClassicalHeatBathMLSI (L:=L) b K α → α≤B := by
  let d (a : ℝ) := a*Real.log a-a+1
  let η := min (d (1/2)) (d (3/2))
  let q := |Real.log (3/2)-Real.log (1/2)|
  have hη : 0<η := by
    apply lt_min
    · simpa [d] using scalar_klein_pos (x:=1/2) (y:=1) (by norm_num) (by norm_num) (by norm_num)
    · simpa [d] using scalar_klein_pos (x:=3/2) (y:=1) (by norm_num) (by norm_num) (by norm_num)
  have hq : 0≤q := abs_nonneg _
  refine ⟨(1+q)/η,div_pos (by linarith) hη,?_⟩
  intro L b K α hL hα
  by_cases hα0 : 0≤α
  · let x : Site L:=(⟨0,hL⟩,⟨0,hL⟩)
    let π : ClassicalConfiguration L → ℝ:=classicalGibbsProb b K
    let f (s : ClassicalConfiguration L) := 1+spin (s x)/2
    have he (s : ClassicalConfiguration L) : f s=1/2 ∨ f s=3/2 := by
      cases hs : s x <;> norm_num [f,spin,hs]
    have hf (s : ClassicalConfiguration L) : 0<f s := by rcases he s with h | h <;> rw [h] <;> norm_num
    have hπ (s : ClassicalConfiguration L) : 0≤π s := (classicalGibbsProb_pos b K s).le
    have hm : ∑s,π s=1 := sum_classicalGibbsProb L b K
    have hs : (∑s,π s*spin (s x))=0 := classical_spin_mean b K x
    have hnorm : ∑ s, π s*f s=1 := by
      calc
        _ = ∑ s, (π s+(π s*spin (s x))/2) := by apply Finset.sum_congr rfl; intro s _; dsimp only [f]; ring
        _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_div,hm,hs]; norm_num
    have hEnt : η ≤ classicalRelativeEntropy π f := by
      have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun s=>π s*η)
        (g:=fun s=>π s*d (f s)) (fun s _ => mul_le_mul_of_nonneg_left (by
          rcases he s with H|H
          · rw [H]; exact min_le_left _ _
          · rw [H]; exact min_le_right _ _) (hπ s))
      rw [←Finset.sum_mul,hm,one_mul] at h
      calc
        _ ≤ _ := h
        _ = (∑ s,π s*f s*Real.log (f s)) - (∑s,π s*f s) + (∑s,π s) := by
          rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s _
          dsimp [d]; ring
        _ = _ := by rw [hnorm,hm]; unfold classicalRelativeEntropy; ring
    have hEdge : classicalLogEdgeForm π (fun y s => classicalHeatBathFlipRate (classicalFlipEnergy b K y s)) f ≤ q := by
      unfold classicalLogEdgeForm
      rw [Finset.sum_eq_single x]
      · have hs' : (∑s,π s*classicalHeatBathFlipRate (classicalFlipEnergy b K x s)*
            (f (flip x s)-f s)*(Real.log (f (flip x s))-Real.log (f s))) ≤
          ∑s,π s*q := by
          apply Finset.sum_le_sum
          intro s _
          have hterm : (f (flip x s)-f s)*(Real.log (f (flip x s))-Real.log (f s)) ≤ q := by
            rcases he (flip x s) with h'|h' <;> rcases he s with h''|h'' <;> rw [h',h'']
            · simp [hq]
            · calc
                _ = Real.log (3/2)-Real.log (1/2) := by ring
                _ ≤ _ := le_abs_self _
            · calc
                _ = Real.log (3/2)-Real.log (1/2) := by ring
                _ ≤ _ := le_abs_self _
            · simp [hq]
          rw [mul_assoc (π s*_)]
          exact (mul_le_mul_of_nonneg_left hterm (mul_nonneg (hπ s) (classicalHeatBathFlipRate_pos _).le)).trans
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (classicalHeatBathFlipRate_le_one _) (hπ s)).trans_eq (mul_one _)) hq)
        rw [←Finset.sum_mul,hm,one_mul] at hs'
        linarith
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro s _
        simp [f,flip_apply_ne hy.symm]
      · simp
    apply (le_div_iff₀ hη).mpr
    exact ((mul_le_mul_of_nonneg_left hEnt hα0).trans ((hα f hf hnorm).trans hEdge)).trans (by linarith)
  · exact (le_of_not_ge hα0).trans (div_nonneg (by linarith) hη.le)

theorem tfim_zero_field_MLSI_rate_equivalence (K : ℝ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ (L : ℕ) (b : Boundary) (α : ℝ), 0<L → 0≤α →
    let Am : ℝ → Prop := fun γ => ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let hQ:=hamiltonian_isHermitian L b K 0
      γ*umegakiEntropy ρ (gibbsDensity _ hQ) ≤ gaussianEntropyProduction hQ (pauliProposals L) ρ
    (HasClassicalHeatBathMLSI (L:=L) b K α → Am (c*α)) ∧
    (Am α → HasClassicalHeatBathMLSI (L:=L) b K (α/C)) := by
  obtain ⟨lo,hlo,hi,hhi,h⟩:=tfim_zero_field_heatBath_MLSI_comparison K
  obtain ⟨B,hB,hupper⟩:=classical_heatBath_MLSI_rate_bounded
  let z:=2*classicalSingleFlipRate 0
  have hz : 0<z:=mul_pos (by norm_num) (classicalSingleFlipRate_pos _)
  let c:=min lo (z/B)
  refine ⟨c,lt_min hlo (div_pos hz hB),hi,hhi,?_⟩
  intro L b α hL hα
  refine ⟨?_,(h L b α).2⟩
  intro hHB ρ
  have hmin : c*α≤min (lo*α) z := by
    apply le_min
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hα
    · calc
        _ ≤ (z/B)*α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα
        _ ≤ (z/B)*B := mul_le_mul_of_nonneg_left (hupper L b K α hL hHB) (div_nonneg hz.le hB.le)
        _ = _ := div_mul_cancel₀ _ hB.ne'
  exact (mul_le_mul_of_nonneg_right hmin (umegakiEntropy_nonneg _ _)).trans ((h L b α).1 hHB ρ)

end TFIMCKG

