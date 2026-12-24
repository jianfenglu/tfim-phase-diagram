module
public import TFIMCKG.FieldCutShortSlabCoarse
/-! At any fixed transverse field, use a sampling slab of width about
1/N and then a sufficiently large but finite spatial coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def fieldSlabCut (M N : ℕ) : ℕ := (M+1)/N

theorem fieldSlabCut_le {M N : ℕ} (h : 2 ≤ N) : fieldSlabCut M N ≤ M := by
  unfold fieldSlabCut
  apply Nat.le_of_lt_succ
  exact Nat.div_lt_self (by omega) (by omega)

theorem fieldSlabCut_ratio_bounds {M N : ℕ} (hN : 2 ≤ N) (hM : 2*N ≤ M+1) :
    1/(2*(N:ℝ)) ≤ ((fieldSlabCut M N:ℕ):ℝ)/((M:ℝ)+1) ∧
    ((fieldSlabCut M N:ℕ):ℝ)/((M:ℝ)+1) ≤ 1/(N:ℝ) := by
  let m := fieldSlabCut M N
  have hn : 0 < N := by omega
  have hu : m*N ≤ M+1 := Nat.div_mul_le_self _ _
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hNmn : N ≤ m*N := by simpa using Nat.mul_le_mul_right N hm
  have hlow : M+1 ≤ 2*(m*N) := by
    have h := Nat.mod_add_div (M+1) N
    have hh := Nat.mod_lt (M+1) hn
    rw [← show m=(M+1)/N from rfl, Nat.mul_comm N m] at h
    omega
  have hu' : (m:ℝ)*(N:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hu
  have hl' : (M:ℝ)+1 ≤ 2*((m:ℝ)*(N:ℝ)) := by exact_mod_cast hlow
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  change 1/(2*(N:ℝ)) ≤ (m:ℝ)/((M:ℝ)+1) ∧ (m:ℝ)/((M:ℝ)+1) ≤ 1/(N:ℝ)
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · exact (div_le_div_iff₀ (by positivity) hn').mpr (by simpa using hu')

theorem fieldSlabCoarse_uniform_parameters {g η : ℝ}
    (hg : 0 ≤ g) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (N : ℕ) (K : ℝ), 2 ≤ N ∧ 0 < K ∧ ∀ M : ℕ, 2*N ≤ M+1 →
      let δ := (fieldSlabCut M N:ℝ)/((M:ℝ)+1)
      1-η ≤ (1-Real.exp (-(K*δ)))*(Real.exp (-2*g*δ)*Real.exp (-2*g*δ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*g/η)
  let N := n+2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hnN : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show n≤N by dsimp [N]; omega)
  let K := 2*(N:ℝ) * (-Real.log (η/2))
  have hK : 0 < K := by
    unfold K
    exact mul_pos (by positivity) (neg_pos.mpr (Real.log_neg (by positivity) (by linarith)))
  refine ⟨N,K,hN,hK,?_⟩
  intro M hM δ
  obtain ⟨hδ,hδ'⟩ := fieldSlabCut_ratio_bounds hN hM
  change 1/(2*(N:ℝ)) ≤ δ at hδ
  change δ ≤ 1/(N:ℝ) at hδ'
  have hRod : 1-η/2 ≤ Real.exp (-2*g*δ)*Real.exp (-2*g*δ) := by
    rw [← Real.exp_add]
    have hNg : 8*g < (N:ℝ)*η := (div_lt_iff₀ hη).mp (hn.trans_le hnN)
    have hs := (le_div_iff₀ hNR).mp hδ'
    have hr : 4*g*δ ≤ η/2 := by
      have h := mul_le_mul_of_nonneg_left hs hg
      rw [mul_one] at h
      have hz : (N:ℝ)*(4*g*δ) ≤ (N:ℝ)*(η/2) := by nlinarith [h]
      exact le_of_mul_le_mul_left hz hNR
    exact (by linarith : 1-η/2 ≤ (-2*g*δ + -2*g*δ)+1).trans (Real.add_one_le_exp _)
  have hBridge : 1-η/2 ≤ 1-Real.exp (-(K*δ)) := by
    have h := mul_le_mul_of_nonneg_left hδ hK.le
    have he : K*(1/(2*(N:ℝ))) = -Real.log (η/2) := by
      unfold K
      field_simp
    rw [he] at h
    have hh : Real.exp (-(K*δ)) ≤ η/2 := by
      rw [←Real.exp_log (show 0 < η/2 by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hp : 0 ≤ 1-η/2 := by linarith
  have hb := mul_le_mul hBridge hRod hp (hp.trans hBridge)
  exact (by nlinarith [sq_nonneg (η/2)] : 1-η ≤ (1-η/2)*(1-η/2)).trans hb

end TFIMCKG
