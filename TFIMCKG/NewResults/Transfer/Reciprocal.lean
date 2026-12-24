module

public import TFIMCKG.NewResults.Transfer.Aligned

/-!
# Aligned interaction bounds and reciprocal pin estimates

K.1 (K.3) and K.3.2 (K.8). For positive width use the comparison
to the mixed interaction of finite fields. At distance one there is
no variable column, so instead use the two Perron equations at the
opposite constant columns.
-/

public section
namespace TFIMCKG

open Matrix

variable {K g : ℝ} {M h : ℕ}

private theorem aligned_partition_le {D L A B a P U V : ℝ} (n : ℕ)
    (hD : 0 < D) (ha : 0 ≤ a) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hA : D * P * D = L ^ (n+2) * A ^ 2 * a)
    (hB : D * U ≤ L ^ (n+1) * (A * B)) (hV : L ^ n * B ^ 2 ≤ V) :
    a * (U ^ 2) ≤ P * V := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hD)).mp
  calc
    _ = a * (D * U) ^ 2 := by ring
    _ ≤ a * (L ^ (n+1) * (A * B)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hD.le hU) hB 2) ha
    _ = L ^ (n+2) * A ^ 2 * a * (L ^ n * B ^ 2) := by ring
    _ = D^2 * (P * (L ^ n * B ^ 2)) := by rw [← hA]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hP) (sq_nonneg _)

namespace TransferSpectrum
variable (S : TransferSpectrum (cylinderTransfer K g K h M))

theorem log_aligned_le (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) (w : ℕ) :
    Real.log (S.aligned (w+2)) ≤ stripInteraction K g M (w+1) h := by
  let E := columnEnergy (h := h) (M := M) K g K
  let J := columnPair (h := h) (M := M) K
  let v := openEnd E 0
  let p := fixedColumn h M true
  have hv (x) : 0 < v x := Real.exp_pos _
  have h₁ := S.mulVec_le_of_growth p hv (fun n x => column_growth_allPlus hK hg hh x n) (w+1)
  have h₂ := S.root_mul_sq_le v w
  have HP := openPartition_pos E J (J p) (J p) w
  have HU := openPartition_pos E J (J p) 0 w
  have HV := openPartition_pos E J 0 0 w
  have ha := zero_lt_one.trans_le (S.one_le_aligned (w+2))
  have hu := (openPartition_left E J 0 p w).le.trans h₁
  have hz := h₂.trans_eq (openPartition_eq E J 0 0 w).symm
  have ht := aligned_partition_le w (Real.exp_pos _) ha.le HP.le HU.le
    (S.scaled_aligned w) hu hz
  have hl := Real.log_le_log (mul_pos ha (sq_pos_of_pos HU)) ht
  rw [Real.log_mul ha.ne' (sq_pos_of_pos HU).ne',Real.log_pow,Real.log_mul HP.ne' HV.ne'] at hl
  norm_num at hl
  rw [stripInteraction_eq_open K g hh]
  exact le_sub_iff_add_le.mpr hl

theorem vec_lower (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) :
    let E := columnEnergy (h := h) (M := M) K g K
    let p := fixedColumn h M true
    Real.exp (E p / 2) ^ 2 ≤ S.root * S.vec p ^ 2 := by
  intro E p
  let q := fixedColumn h M false
  let J := columnPair (h := h) (M := M) K
  let T := cylinderTransfer K g K h M
  let v := openEnd E 0
  let β := S.vec ⬝ᵥ v
  have hv (x) : 0 < v x := Real.exp_pos _
  have hv' (x) : v x = Real.exp (E x / 2) := by simp [v,openEnd]
  have h₀ := S.mulVec_le_of_growth p hv (fun n x => column_growth_allPlus hK hg hh x n) 0
  change (T ^ 0 *ᵥ v) p ≤ _ at h₀
  rw [pow_zero,one_mulVec,hv',pow_zero,one_mul] at h₀
  have hq : E q = E p := columnEnergy_reverse K g K p
  have hβ : 0 < β := S.dot_pos hv
  have hs (y) : 2 * Real.exp (E p / 2) * v y ≤ T p y + T q y := by
    have hn : J q y = -(J p y) := by
      simp only [J,columnPair_fixed,spin,Bool.false_eq_true,↓reduceIte,columnField,
        mul_neg,mul_one,Finset.sum_neg_distrib,q,p]
    have ha : 2 ≤ Real.exp (J p y) + Real.exp (J q y) := by
      rw [hn]
      linarith only [Real.add_one_le_exp (J p y),Real.add_one_le_exp (-(J p y))]
    change _ ≤ openKernel E J p y + openKernel E J q y
    rw [openKernel,Matrix.of_apply,Matrix.of_apply,hq]
    calc
      _ ≤ Real.exp (E p / 2) * (Real.exp (J p y) + Real.exp (J q y)) * v y := by
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le) (hv y).le
      _ = _ := by rw [hv',mul_add,add_mul]
  have ht : 2 * Real.exp (E p / 2) * β ≤ (T *ᵥ S.vec) p + (T *ᵥ S.vec) q := by
    rw [show β = v ⬝ᵥ S.vec from dotProduct_comm _ _]
    simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hs i) (S.vec_pos _).le
  have he : T *ᵥ S.vec = S.root • S.vec := S.eigen
  have hvq : S.vec p = S.vec q := S.vec_eq_of_diag (cylinderTransfer_fixed_diag K g K h M)
  rw [he,Pi.smul_apply,Pi.smul_apply,← hvq,smul_eq_mul] at ht
  have h₁ : Real.exp (E p / 2) * β ≤ S.root * S.vec p := by linarith only [ht]
  apply (mul_le_mul_iff_left₀ hβ).mp
  rw [sq,mul_assoc]
  calc
    _ ≤ (S.vec p * β) * (Real.exp (E p / 2) * β) := by
      exact mul_le_mul_of_nonneg_right h₀ (mul_pos (Real.exp_pos _) hβ).le
    _ ≤ (S.vec p * β) * (S.root * S.vec p) :=
      mul_le_mul_of_nonneg_left h₁ (mul_pos (S.vec_pos _) hβ).le
    _ = _ := by ring

theorem aligned_mul_opposed_one (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) :
    S.aligned 1 * S.opposed 1 ≤ 1 := by
  let E := columnEnergy (h := h) (M := M) K g K
  let p := fixedColumn h M true
  let q := fixedColumn h M false
  let J := columnPair (h := h) (M := M) K
  let T := cylinderTransfer K g K h M
  have he : T p p * T p q = (Real.exp (E p / 2) ^ 2) ^ 2 := by
    have hn : J p q = -(J p p) := by
      rw [show J p q = J q p from columnPair_comm K p q]
      simp only [J,columnPair_fixed,spin,Bool.false_eq_true,↓reduceIte,columnField,
        mul_neg,mul_one,Finset.sum_neg_distrib,q,p]
    have hq : E q = E p := columnEnergy_reverse K g K p
    change openKernel E J p p * openKernel E J p q = _
    simp only [openKernel,Matrix.of_apply,hn,hq,pow_two,← Real.exp_add]
    congr 1
    ring
  let c := S.root * S.vec p ^ 2
  have hp : 0 < c := mul_pos S.root_pos (sq_pos_of_pos (S.vec_pos p))
  have ha : T p p = c * S.aligned 1 := by
    simpa only [T,p,q,c,aligned,opposed,pow_one] using S.power_pin (cylinderTransfer_fixed_diag K g K h M) 1
  have hb : T p q = c * S.opposed 1 := by
    simpa only [T,p,q,c,aligned,opposed,pow_one] using S.power_cross (cylinderTransfer_fixed_diag K g K h M) 1
  rw [ha,hb,mul_mul_mul_comm,← sq] at he
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  rw [he,mul_one]
  exact pow_le_pow_left₀ (sq_nonneg _) (S.vec_lower hK hg hh) _

theorem opposed_le_inv (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h)
    (n : ℕ) (hn : 1 ≤ n) : S.opposed n ≤ 1 / S.aligned n := by
  have hA := zero_lt_one.trans_le (S.one_le_aligned n)
  rw [le_div_iff₀ hA,mul_comm]
  rcases n with _|(_|w)
  · omega
  · exact S.aligned_mul_opposed_one hK hg hh
  · have hl := (stripInteraction_bounds hK hg hh M (w+1)).2
    rw [S.stripWall_eq hh] at hl
    rw [← Real.log_le_log_iff (mul_pos hA (S.opposed_pos _ hn)) zero_lt_one,
      Real.log_one, Real.log_mul hA.ne' (S.opposed_pos _ hn).ne']
    linarith only [hl,S.log_aligned_le hK hg hh w]

end TransferSpectrum

end TFIMCKG
