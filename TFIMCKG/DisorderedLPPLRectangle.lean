module
public import TFIMCKG.DisorderedLPPLParameters
public import TFIMCKG.FieldCutSpaceTime
/-! Transfer the manuscript's finite BG supplier and branching constants
from the top strictly disordered point to the entire interaction ramp. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem disorderedFreeSquareBG_rectangle {K J g g₀ C ξ : ℝ}
    (hJ : 0≤J) (hJK : J≤K) (hg₀ : 0≤g₀) (hg : g₀≤g)
    (hTop : DisorderedFreeSquareBG K g₀ C ξ) : DisorderedFreeSquareBG J g C ξ := by
  intro N x y u hu
  exact (fieldCut_traceCorrelation_order N .free hJ hJK hg₀ hg x y u hu).2.trans
    (hTop N x y u hu)

theorem disorderedColumnReconstructionConstant_mono_coupling {J K g : ℝ}
    (hJ : 0≤J) (hJK : J≤K) (hg : 0≤g) :
    disorderedColumnReconstructionConstant J g≤disorderedColumnReconstructionConstant K g := by
  unfold disorderedColumnReconstructionConstant
  have hExpJ : 1≤Real.exp (8*J) := Real.one_le_exp (by positivity)
  have hExpJK : Real.exp (8*J)≤Real.exp (8*K) := Real.exp_le_exp.mpr (by linarith)
  have hGT : 0≤g*Real.tanh g := mul_nonneg hg
    (by rw [Real.tanh_eq_sinh_div_cosh];exact div_nonneg (Real.sinh_nonneg_iff.mpr hg) (Real.cosh_pos g).le)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (add_le_add_right hExpJK 1) (sq_nonneg g)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (sub_le_sub_right hExpJK 1) hExpJK (by positivity)
        (sub_nonneg.mpr (hExpJ.trans hExpJK))) hGT

theorem disorderedLPPLBranchBound_mono_coupling {J K g C ξ : ℝ}
    (hJ : 0≤J) (hJK : J≤K) (hg : 0≤g) (hC : 0≤C) (hξ : 0≤ξ) (L : ℕ) :
    disorderedLPPLBranchBound J g C ξ L≤disorderedLPPLBranchBound K g C ξ L := by
  unfold disorderedLPPLBranchBound
  have h₁ : 2*(64*J*(2*C))*(1+6*ξ)≤2*(64*K*(2*C))*(1+6*ξ) := by
    have hh : 0≤1+6*ξ := by positivity
    gcongr
  have h₂ := mul_le_mul_of_nonneg_left
    (disorderedColumnReconstructionConstant_mono_coupling hJ hJK hg) (by norm_num : (0:ℝ)≤2)
  exact mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Real.exp_pos _).le

def disorderedLPPLParameters_restrict_coupling {J K g C ξ : ℝ} {k₀ : ℕ}
    (q : DisorderedLPPLParameters K g C ξ k₀)
    (hJ : 0≤J) (hJK : J≤K) (hg : 0≤g) (hC : 0≤C) (hξ : 0≤ξ) :
    DisorderedLPPLParameters J g C ξ k₀ where
  L := q.L
  hL := q.hL
  p := q.p
  hp := q.hp
  hp1 := q.hp1
  hLocal := (disorderedLPPLBranchBound_mono_coupling hJ hJK hg hC hξ q.L).trans q.hLocal
  t := q.t
  z := q.z
  ht := q.ht
  htz := q.htz
  hGate := q.hGate
  ε := q.ε
  hε := q.hε
  α := q.α
  hα := q.hα
  M := q.M
  hM := q.hM
  absorption := q.absorption

end TFIMCKG
