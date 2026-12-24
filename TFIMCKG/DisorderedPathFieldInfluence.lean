module
public import TFIMCKG.DisorderedPathBridgeLikelihood
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! The exact finite normalized field interpolation behind the first
part of Supplement Lemma 2.3. Only the equilibrium covariance estimate
is a named supplier; partition derivatives are retained. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

def disorderedFiniteFieldMean (q u F : Ω→ℝ) (θ : ℝ) : ℝ :=
  (∑ ω,q ω*Real.exp (θ*u ω)*F ω) / (∑ ω,q ω*Real.exp (θ*u ω))

def disorderedFiniteFieldCov (q u F G : Ω→ℝ) (θ : ℝ) : ℝ :=
  disorderedFiniteFieldMean q u (fun ω=>F ω*G ω) θ -
    disorderedFiniteFieldMean q u F θ * disorderedFiniteFieldMean q u G θ

private theorem disorderedFiniteFieldDen_pos (q u : Ω→ℝ)
    (hq : ∀ ω,0≤q ω) (hs : ∑ ω,q ω=1) (θ : ℝ) :
    0 < ∑ ω,q ω*Real.exp (θ*u ω) := by
  have h : ∃ ω,0<q ω := by
    by_contra! hn
    have hh : (∑ i,q i)≤0 := Finset.sum_nonpos (fun i _=>hn i)
    linarith only [hs,hh]
  obtain ⟨ω,hω⟩ := h
  refine (mul_pos hω (Real.exp_pos (θ*u ω))).trans_le (Finset.single_le_sum
    (f:=fun i=>q i*Real.exp (θ*u i)) ?_ (Finset.mem_univ ω))
  intro i _
  exact mul_nonneg (hq i) (Real.exp_pos _).le

theorem disorderedFiniteFieldMean_hasDerivAt (q u F : Ω→ℝ)
    (hq : ∀ ω,0≤q ω) (hs : ∑ ω,q ω=1) (θ : ℝ) :
    HasDerivAt (disorderedFiniteFieldMean q u F) (disorderedFiniteFieldCov q u F u θ) θ := by
  let Z (t : ℝ) := ∑ ω,q ω*Real.exp (t*u ω)
  let P (G : Ω→ℝ) (t : ℝ) := ∑ ω,q ω*Real.exp (t*u ω)*G ω
  have hD (ω : Ω) : HasDerivAt (fun t : ℝ=>q ω*Real.exp (t*u ω))
      (q ω*Real.exp (θ*u ω)*u ω) θ := by
    have h := (((hasDerivAt_id θ).mul_const (u ω)).exp).const_mul (q ω)
    convert h using 1
    · rfl
    · change q ω*Real.exp (θ*u ω)*u ω = q ω*(Real.exp (θ*u ω)*(1*u ω))
      ring
  have hZ : HasDerivAt Z (P u θ) θ :=
    HasDerivAt.fun_sum (fun ω _=>hD ω)
  have hP : HasDerivAt (P F) (P (fun ω=>F ω*u ω) θ) θ := by
    unfold P
    apply HasDerivAt.fun_sum
    intro ω _
    convert (hD ω).mul_const (F ω) using 1
    ring
  have hp : 0<Z θ := disorderedFiniteFieldDen_pos q u hq hs θ
  have h := hP.div hZ hp.ne'
  change HasDerivAt (fun t=>P F t/Z t)
    (P (fun ω=>F ω*u ω) θ / Z θ - (P F θ / Z θ)*(P u θ / Z θ)) θ
  convert h using 1
  field_simp [hp.ne']

theorem disorderedFiniteFieldMean_boundary_influence (q u F : Ω→ℝ)
    (hq : ∀ ω,0≤q ω) (hs : ∑ ω,q ω=1) (C : ℝ)
    (hCov : ∀ t∈Set.Icc (-1:ℝ) 1, |disorderedFiniteFieldCov q u F u t|≤C) :
    |disorderedFiniteFieldMean q u F 1-disorderedFiniteFieldMean q u F (-1)|≤2*C := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t∈Set.Icc (-1:ℝ) 1)=>(disorderedFiniteFieldMean_hasDerivAt q u F hq hs t).hasDerivWithinAt)
    (fun t hT => (Real.norm_eq_abs _).symm ▸ hCov t (Set.Ico_subset_Icc_self hT))
    1 (Set.right_mem_Icc.mpr (by norm_num))
  norm_num [Real.norm_eq_abs,mul_comm] at h
  exact h.trans_eq (mul_comm _ _)

end TFIMCKG
