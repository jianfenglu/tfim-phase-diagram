module
public import TFIMCKG.DisorderedLPPLFlowEnvelope
public import TFIMCKG.SpinCutPropagation
public import Mathlib.Analysis.Calculus.Deriv.Pow
/-! The manuscript's two-stage cubic path rescaled from [0,2] to [0,1].
The global extensions below give ordinary derivatives even at the
switch and avoid a hidden smoothness premise in the flow theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical Topology BigOperators Matrix Matrix.Norms.L2Operator

def disorderedCubic (t : ℝ) : ℝ := 3*t^2-2*t^3
def disorderedCubicPositive (t : ℝ) : ℝ := if t≤0 then 0 else disorderedCubic t

def disorderedCubicPositiveD (t : ℝ) : ℝ :=
  let u := max t 0
  6*u-6*u^2

private theorem disorderedCubic_deriv (t : ℝ) :
    HasDerivAt disorderedCubic (6*t-6*t^2) t := by
  unfold disorderedCubic
  convert ((((hasDerivAt_id t).pow 2).const_mul 3).sub (((hasDerivAt_id t).pow 3).const_mul 2))
    using 1
  · rfl
  · simp only [id_eq]
    ring

theorem disorderedCubicPositive_deriv (t : ℝ) :
    HasDerivAt disorderedCubicPositive (disorderedCubicPositiveD t) t := by
  rcases lt_trichotomy t 0 with hn|he|hp
  · have hd : disorderedCubicPositiveD t=0 := by simp [disorderedCubicPositiveD,max_eq_right hn.le]
    rw [hd]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with u hu
    exact ite_eq_left (le_of_lt hu)
  · subst t
    have hd : disorderedCubicPositiveD 0=0 := by simp [disorderedCubicPositiveD]
    rw [hd]
    have hzero : disorderedCubicPositive 0=(0:ℝ) := by simp [disorderedCubicPositive]
    have hpoly : HasDerivAt disorderedCubic 0 0 := by simpa using disorderedCubic_deriv 0
    have hl : HasDerivWithinAt disorderedCubicPositive 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro u hu
        exact ite_eq_left hu
      · exact hzero
    have hr : HasDerivWithinAt disorderedCubicPositive 0 (Ici 0) 0 := by
      apply hpoly.hasDerivWithinAt.congr
      · intro u hu
        by_cases hu' : u≤0
        · have he : u=0 := le_antisymm hu' hu
          subst u
          simp [disorderedCubicPositive,disorderedCubic]
        · exact ite_eq_right hu'
      · simp [disorderedCubicPositive,disorderedCubic]
    have hU : Iic (0:ℝ) ∪ Ici 0=univ := by
      ext u
      simp only [mem_union,mem_Iic,mem_Ici,mem_univ,iff_true]
      exact le_total u 0
    exact (hl.union hr).hasDerivAt (by rw [hU]; exact univ_mem)
  · have hd : disorderedCubicPositiveD t=6*t-6*t^2 := by
      simp [disorderedCubicPositiveD,max_eq_left hp.le]
    rw [hd]
    refine (disorderedCubic_deriv t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with u hu
    exact ite_eq_right (not_le_of_gt hu)

private theorem disorderedCubicPositiveD_bound (t : ℝ) (ht : t≤1) :
    0≤disorderedCubicPositiveD t ∧ disorderedCubicPositiveD t≤3/2 := by
  let u := max t 0
  have hu : 0≤u := le_max_right _ _
  have hu' : u≤1 := max_le ht (by norm_num)
  unfold disorderedCubicPositiveD
  refine ⟨?_,?_⟩
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  · nlinarith [sq_nonneg (2*u-1)]

theorem disorderedCubicPositive_range (t : ℝ) (ht : t≤1) :
    disorderedCubicPositive t∈Icc (0:ℝ) 1 := by
  unfold disorderedCubicPositive
  by_cases h : t≤0
  · simp [h]
  · rw [ite_eq_right h]
    have hu : 0≤t := (lt_of_not_ge h).le
    constructor
    · unfold disorderedCubic
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
    · unfold disorderedCubic
      nlinarith [mul_nonneg (sq_nonneg (1-t)) (show 0≤1+2*t by linarith)]

def disorderedManuscriptK (K t : ℝ) : ℝ := K*disorderedCubicPositive (2*t-1)
def disorderedManuscriptG (g t : ℝ) : ℝ := g*(1-disorderedCubicPositive (1-2*t))
def disorderedManuscriptKd (K t : ℝ) : ℝ := K*2*disorderedCubicPositiveD (2*t-1)
def disorderedManuscriptGd (g t : ℝ) : ℝ := g*2*disorderedCubicPositiveD (1-2*t)

theorem disorderedManuscriptK_deriv (K t : ℝ) :
    HasDerivAt (disorderedManuscriptK K) (disorderedManuscriptKd K t) t := by
  have h := ((hasDerivAt_id t).const_mul 2).sub_const 1
  have hh := ((disorderedCubicPositive_deriv (2*t-1)).comp t h).const_mul K
  convert hh using 1
  · rfl
  · unfold disorderedManuscriptKd
    ring

theorem disorderedManuscriptG_deriv (g t : ℝ) :
    HasDerivAt (disorderedManuscriptG g) (disorderedManuscriptGd g t) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2)
  have hh := ((hasDerivAt_const t (1:ℝ)).sub
    ((disorderedCubicPositive_deriv (1-2*t)).comp t h)).const_mul g
  convert hh using 1
  · rfl
  · unfold disorderedManuscriptGd
    ring

theorem disorderedManuscript_path_dichotomy (K g : ℝ) (hK : 0≤K)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    disorderedManuscriptK K s=0 ∨
      (0≤disorderedManuscriptK K s ∧ disorderedManuscriptK K s≤K ∧ disorderedManuscriptG g s=g) := by
  by_cases h : s≤1/2
  · left
    simp [disorderedManuscriptK,disorderedCubicPositive,show 2*s-1≤0 by linarith]
  · right
    have hu := disorderedCubicPositive_range (2*s-1) (by linarith [hs.2])
    refine ⟨mul_nonneg hK hu.1,mul_le_of_le_one_right hK hu.2,?_⟩
    simp [disorderedManuscriptG,disorderedCubicPositive,show 1-2*s≤0 by linarith only [lt_of_not_ge h]]

theorem disorderedManuscript_derivatives_bound (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    |disorderedManuscriptKd K s|≤3*K ∧ |disorderedManuscriptGd g s|≤3*g := by
  have h₁ := disorderedCubicPositiveD_bound (2*s-1) (by linarith [hs.2])
  have h₂ := disorderedCubicPositiveD_bound (1-2*s) (by linarith [hs.1])
  change |K*2*disorderedCubicPositiveD (2*s-1)|≤3*K ∧ |g*2*disorderedCubicPositiveD (1-2*s)|≤3*g
  rw [abs_of_nonneg (mul_nonneg (by positivity) h₁.1),
    abs_of_nonneg (mul_nonneg (by positivity) h₂.1)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h₁.2 hK]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂.2 hg]

theorem disorderedManuscript_continuous_rate (K g : ℝ) :
    Continuous (disorderedManuscriptKd K) ∧ Continuous (disorderedManuscriptGd g) := by
  unfold disorderedManuscriptKd disorderedManuscriptGd disorderedCubicPositiveD
  constructor <;> fun_prop

theorem disorderedManuscriptPathLPPL {K g C ξ : ℝ} (hK : 0≤K)
    (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (R₀ : ℕ) (hR₀ : 0<R₀) :
    ∃ F α : ℝ,0≤F ∧ 0<α ∧
      ∀ (N : ℕ) (b : Boundary) {q : Type} (i : q→Site N)
        (X : q→ℝ→SpinCutMatrix (Site N)),
        (∀ x,∀s∈Icc (0:ℝ) 1,
          X x s∈spinCutAlgebra (spinLightConeBall b (i x) R₀:Set (Site N))) →
        (∀ x,∀s∈Icc (0:ℝ) 1,‖X x s‖≤1) →
        exteriorTFIMPathLPPL N b (disorderedManuscriptK K) (disorderedManuscriptG g) i R₀ X F α := by
  obtain ⟨F,α,hF,hα,h⟩ := disorderedTFIMPathLPPL_of_BG_DSS hg hC hξ hBG hDSS R₀ hR₀
  refine ⟨F,α,hF,hα,?_⟩
  intro N b q i X hS hN
  exact h N b (disorderedManuscriptK K) (disorderedManuscriptG g) i X
    (disorderedManuscript_path_dichotomy K g hK) hS hN

end TFIMCKG
