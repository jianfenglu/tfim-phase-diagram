module

public import TFIMCKG.NewResults.Walls.Forward
public import TFIMCKG.NewResults.Slab.Pair
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Transverse boundary comparison for finite walls

K.3.1 and K.3.4. Keep the two ghost profiles fixed and increase
only the transverse wrap. Both stars are retained at width one.
-/

@[expose] public noncomputable section
namespace TFIMCKG

section Ghost
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (src dst : E → V) {J P : E → ℝ} {a d : V → ℝ}

theorem neutralWallCost_nonneg (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ neutralWallCost src dst J a d := by
  have h := (disorderedIsingZeroTwoPoint_mem_unit (wallGhostSrc src) (wallGhostDst dst)
    (wallGhostCoupling_nonneg hJ ha hd) (.inr false) (.inr true)).1
  rw [disorderedIsingZeroTwoPoint_wallGhost] at h
  have hh := Real.artanh_nonneg h
  rw [Real.artanh_tanh] at hh
  unfold neutralWallCost
  linarith only [hh]

theorem neutralWallCost_mono (hJ : ∀ e, 0 ≤ J e) (hJP : ∀ e, J e ≤ P e)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    neutralWallCost src dst J a d ≤ neutralWallCost src dst P a d := by
  have hm : ∀ e, wallGhostCoupling J a d e ≤ wallGhostCoupling P a d e := by
    rintro (e | v | v)
    · exact hJP e
    · exact le_rfl
    · exact le_rfl
  have h := disorderedIsingZeroTwoPoint_mono (wallGhostSrc src) (wallGhostDst dst)
    (wallGhostCoupling_nonneg hJ ha hd) hm (.inr false) (.inr true)
  rw [disorderedIsingZeroTwoPoint_wallGhost,disorderedIsingZeroTwoPoint_wallGhost] at h
  have hh := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (Real.tanh_lt_one _) h
  rw [Real.artanh_tanh,Real.artanh_tanh] at hh
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hh

end Ghost

variable {w h M : ℕ} {K g : ℝ}

theorem stripWall_eq_neutral (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g : ℝ) (M w : ℕ) :
    stripWall d K g M w h =
      neutralWallCost (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K 0 (seamStrength d K)) g)
        (stripField (w := w) (h := h) K false) (stripField K true) := by
  rw [stripWall,stripLogZ_eq_fieldLogZ d hd,stripLogZ_eq_fieldLogZ d hd,
    sub_sub_sub_cancel_right,one_smul,one_smul,neg_one_smul,neutralWallCost]

theorem stripWall_nonneg (hK : 0 ≤ K) (hg : 0 < g) (d : Boundary)
    (hd : d = .periodic → 3 ≤ h) (M w : ℕ) : 0 ≤ stripWall d K g M w h := by
  rw [stripWall_eq_neutral d hd]
  exact neutralWallCost_nonneg _ _ (graphFKCoupling_nonneg _ _ _ hg
    (cylinderCoupling_nonneg hK le_rfl (by unfold seamStrength; split <;> first | assumption | exact le_rfl)))
    (stripField_nonneg hK _) (stripField_nonneg hK _)

theorem stripWall_free_le_periodic (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) (M w : ℕ) :
    stripWall .free K g M w h ≤ stripWall .periodic K g M w h := by
  rw [stripWall_eq_neutral .free (by simp),stripWall_eq_neutral .periodic (fun _ => hh)]
  refine neutralWallCost_mono _ _ (graphFKCoupling_nonneg _ _ _ hg
    (cylinderCoupling_nonneg hK le_rfl le_rfl)) ?_ (stripField_nonneg hK _) (stripField_nonneg hK _)
  rintro (⟨e,t⟩ | v)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [cylinderCoupling,axialCoupling,seamStrength]
    split <;> simp [hK]
  · exact le_rfl

theorem logMeanExp_sub_le {X : Type} [Fintype X] [Nonempty X] (F G : X → ℝ)
    {C : ℝ} (h : ∀ x, F x - G x ≤ C) :
    logMeanExp F - logMeanExp G ≤ C := by
  have hp : 0 < ∑ x, Real.exp (F x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hq : 0 < ∑ x, Real.exp (G x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [logMeanExp,logMeanExp,sub_sub_sub_cancel_right,sub_le_iff_le_add,
    ← Real.log_exp C, ← Real.log_mul (Real.exp_pos _).ne' hq.ne']
  refine Real.log_le_log hp ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (h x))

theorem abs_traceField_le (hK : 0 ≤ K) (x : SlabTrace M) : |traceField K x| ≤ K := by
  have he (t : Fin (M+1)) : |spin (x t)| = 1 := by cases x t <;> norm_num [spin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,he,abs_div,abs_of_nonneg hK,Nat.abs_cast,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

theorem stripWall_le (hK : 0 ≤ K) (g : ℝ) (d : Boundary)
    (hd : d = .periodic → 3 ≤ h) (M : ℕ) (hw : 1 ≤ w) :
    stripWall d K g M w h ≤ 2 * K * h := by
  apply logMeanExp_sub_le
  intro z
  rw [stripAction_eq d hd,stripAction_eq d hd,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  let r : Fin w := ⟨w - 1,by omega⟩
  have he (i : Fin w) : i.val + 1 = w ↔ i = r := by simp only [r,Fin.ext_iff]; omega
  simp only [he,Finset.sum_ite_irrel,Finset.sum_const_zero,Fintype.sum_ite_eq',mul_one,
    mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,← two_mul]
  have hq : (∑ j : Fin h, traceField K (z (r,j))) ≤ ∑ _ : Fin h, K :=
    Finset.sum_le_sum fun j _ => (abs_le.mp (abs_traceField_le hK (z (r,j)))).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hq
  rw [mul_assoc,mul_comm K]
  exact mul_le_mul_of_nonneg_left hq (by norm_num)

end TFIMCKG
