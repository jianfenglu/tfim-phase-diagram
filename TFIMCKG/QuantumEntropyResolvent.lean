module
public import TFIMCKG.EntropyKlein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A finite-interval variational approach to quantum data processing, without
any infinite-endpoint resolvent. This file proves the scalar integral and the
two independent eigenbasis formula for the project's own Umegaki entropy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix BigOperators Interval ComplexOrder

def entropyResolventDenom (x y u : ℝ) : ℝ := (1-u)*y+u*x

theorem entropyResolventDenom_pos {x y u : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : u ∈ Icc (0:ℝ) 1) : 0 < entropyResolventDenom x y u := by
  unfold entropyResolventDenom
  by_cases hu' : u = 0
  · simpa [hu'] using hy
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hy.le)
    (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hu')) hx)

def scalarEntropyResolvent (x y u : ℝ) : ℝ := (x-y)^2/entropyResolventDenom x y u

theorem scalarEntropyResolvent_continuousOn {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    ContinuousOn (scalarEntropyResolvent x y) (uIcc 0 1) := by
  apply ContinuousOn.div continuousOn_const
  · unfold entropyResolventDenom; fun_prop
  · intro u hu
    exact (entropyResolventDenom_pos hx hy (by simpa [uIcc_of_le zero_le_one] using hu)).ne'

theorem scalar_klein_as_resolvent {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    x*(Real.log x-Real.log y)-x+y =
      ∫ u in (0:ℝ)..1, (1-u)*scalarEntropyResolvent x y u := by
  let d (u : ℝ) := entropyResolventDenom x y u
  let F (u : ℝ) := x*Real.log (d u)-d u
  have hd (u : ℝ) : HasDerivAt d (x-y) u := by
    have h1 := ((hasDerivAt_id u).const_sub 1).mul_const y
    have h2 := (hasDerivAt_id u).mul_const x
    convert h1.add h2 using 1
    · rfl
    · ring
  have hpos (u : ℝ) (h : u∈uIcc (0:ℝ) 1) : 0 < d u :=
    entropyResolventDenom_pos hx hy (by simpa [uIcc_of_le zero_le_one] using h)
  have hF (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
      HasDerivAt F ((1-u)*scalarEntropyResolvent x y u) u := by
    have h := (((Real.hasDerivAt_log (hpos _ hu).ne').comp u (hd u)).const_mul x).sub (hd u)
    convert h using 1
    · rfl
    unfold scalarEntropyResolvent
    change _ = x*((d u)⁻¹*(x-y))-(x-y)
    change (1-u)*((x-y)^2/d u) = _
    field_simp [(hpos _ hu).ne']
    dsimp [d,entropyResolventDenom]
    ring
  have hi : IntervalIntegrable (fun u => (1-u)*scalarEntropyResolvent x y u) volume 0 1 :=
    (ContinuousOn.mul (show ContinuousOn (fun u : ℝ => 1-u) (uIcc 0 1) by fun_prop) (scalarEntropyResolvent_continuousOn hx hy)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  simp [F,d,entropyResolventDenom]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

def quantumEntropyResolvent (ρ σ : FaithfulDensityMatrix n) (u : ℝ) : ℝ :=
  ∑ i, ∑ j,
    scalarEntropyResolvent (ρ.posDef.isHermitian.eigenvalues i) (σ.posDef.isHermitian.eigenvalues j) u *
      eigenbasisOverlap ρ.posDef.isHermitian σ.posDef.isHermitian i j

theorem quantumEntropyResolvent_continuousOn (ρ σ : FaithfulDensityMatrix n) :
    ContinuousOn (quantumEntropyResolvent ρ σ) (uIcc (0:ℝ) 1) := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (scalarEntropyResolvent_continuousOn (ρ.posDef.eigenvalues_pos i)
    (σ.posDef.eigenvalues_pos j)).mul continuousOn_const

theorem umegakiEntropy_as_resolvent (ρ σ : FaithfulDensityMatrix n) :
    umegakiEntropy ρ σ = ∫ u in (0 : ℝ)..1, (1-u)*quantumEntropyResolvent ρ σ u := by
  let H (i j : n) (u : ℝ) :=
    (1-u) * scalarEntropyResolvent (ρ.posDef.isHermitian.eigenvalues i)
      (σ.posDef.isHermitian.eigenvalues j) u * eigenbasisOverlap ρ.posDef.isHermitian σ.posDef.isHermitian i j
  have hH (i j : n) : ContinuousOn (H i j) (uIcc (0:ℝ) 1) :=
    ((ContinuousOn.mul (show ContinuousOn (fun u : ℝ => 1-u) (uIcc 0 1) by fun_prop) (scalarEntropyResolvent_continuousOn (ρ.posDef.eigenvalues_pos i)
      (σ.posDef.eigenvalues_pos j)))).mul continuousOn_const
  have he (u : ℝ) : (1-u)*quantumEntropyResolvent ρ σ u = ∑i, ∑j,H i j u := by
    simp [quantumEntropyResolvent,Finset.mul_sum,H,mul_assoc]
  rw [umegakiEntropy_eq_sum_klein]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun i _ => (continuousOn_finsetSum _ (fun j _ => hH i j)).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun j _ => (hH i j).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [H]
  rw [intervalIntegral.integral_mul_const, ←scalar_klein_as_resolvent (ρ.posDef.eigenvalues_pos i)
    (σ.posDef.eigenvalues_pos j)]

end TFIMCKG

