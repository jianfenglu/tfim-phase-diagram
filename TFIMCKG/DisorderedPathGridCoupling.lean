module
public import TFIMCKG.DisorderedPathFieldInfluence
public import TFIMCKG.SpinBasis
/-! From a monotone grid coupling, fixed-time magnetization gaps control
all bounded grid observables by a linear number of time points. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGridDominated {n : ℕ} (r s : Fin n→Bool) : Prop :=
  ∀ j, r j = true → s j=true

theorem disorderedGrid_diff_spin {n : ℕ} {r s : Fin n→Bool}
    (h : disorderedGridDominated r s) (j : Fin n) :
    spin (s j)-spin (r j)=2*(if r j≠s j then 1 else 0:ℝ) := by
  have hj := h j
  cases hr : r j <;> cases hs : s j <;> simp_all [spin] <;> norm_num

theorem disorderedGrid_diff_test {n : ℕ} {r s : Fin n→Bool}
    (h : disorderedGridDominated r s) (F : (Fin n→Bool)→ℝ)
    (hF : ∀ w, |F w| ≤1) :
    |F s-F r| ≤∑ j, (spin (s j)-spin (r j)) := by
  simp_rw [disorderedGrid_diff_spin h]
  by_cases hs : r=s
  · subst s
    simp
  · obtain ⟨j,hj⟩ : ∃ j,r j≠s j := by
      by_contra! hc
      exact hs (funext hc)
    have h₂ : |F s-F r| ≤2 := by
      have hS := abs_le.mp (hF s)
      have hR := abs_le.mp (hF r)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply h₂.trans
    calc
      _ = 2*(if r j≠s j then (1:ℝ) else 0) := by simp [hj]
      _ ≤ _ := Finset.single_le_sum (f:=fun i : Fin n=>2*(if r i≠s i then (1:ℝ) else 0))
        (fun i _=>mul_nonneg (by norm_num) (by split <;> norm_num)) (Finset.mem_univ j)

theorem disorderedGridCoupled_test_bound {n : ℕ} (π : ((Fin n→Bool)×(Fin n→Bool))→ℝ)
    (hπ : ∀ u,0≤π u)
    (hMono : ∀ u,0<π u→disorderedGridDominated u.1 u.2)
    (F : (Fin n→Bool)→ℝ) (hF : ∀ w,|F w| ≤1) (D : Fin n→ℝ)
    (hMag : ∀ j,(∑ u,π u*(spin (u.2 j)-spin (u.1 j)))≤D j) :
    |∑ u,π u*(F u.2-F u.1)| ≤∑ j,D j := by
  calc
    _ ≤ ∑ u,|π u*(F u.2-F u.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u,π u*∑ j,(spin (u.2 j)-spin (u.1 j)) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : π u=0
      · simp [hu]
      · rw [abs_mul,abs_of_nonneg (hπ u)]
        exact mul_le_mul_of_nonneg_left (disorderedGrid_diff_test (hMono u (lt_of_le_of_ne (hπ u) (Ne.symm hu))) F hF) (hπ u)
    _ = ∑ j,∑ u,π u*(spin (u.2 j)-spin (u.1 j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun j _=>hMag j)

end TFIMCKG
