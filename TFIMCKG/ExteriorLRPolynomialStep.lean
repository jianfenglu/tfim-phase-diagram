module
public import TFIMCKG.ExteriorLRKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Deterministic Dyson induction for finite shell supports. The matrix
Duhamel proof supplies the explicitly integrated recursion premise.
There is no integral of a supremum over operator-space tests here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped BigOperators

def exteriorLRTimeCoeff (m : ℕ) (t : ℝ) : ℝ :=
  ((2:ℝ)^m/(m.factorial:ℝ))*t^m

theorem exterior_lr_timeCoeff_nonneg (m : ℕ) {t : ℝ} (ht : 0≤t) :
    0≤exteriorLRTimeCoeff m t := by unfold exteriorLRTimeCoeff; positivity

theorem exterior_lr_integrated_timeCoeff (m : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,2*exteriorLRTimeCoeff m s)=exteriorLRTimeCoeff (m+1) t := by
  unfold exteriorLRTimeCoeff
  simp only [←mul_assoc,intervalIntegral.integral_const_mul,integral_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ (2:ℝ)]
  push_cast
  have hf : (m.factorial:ℝ)≠0 := by positivity
  have hm : (m:ℝ)+1≠0 := by positivity
  field_simp [hf,hm] <;> ring

def exteriorLRDysonPartial {ι : Type*} [Fintype ι] (W : ι→ι→ℝ)
    (f : ι→ℝ) (Jtot : ℝ) (X : Finset ι) (n : ℕ) (t : ℝ) : ℝ :=
  (∑ m∈Finset.range n,exteriorLRTimeCoeff m t*(∑ u∈X,exteriorLRKernelIter W f m u))+
    exteriorLRTimeCoeff n t*Jtot^n

/-- Input c is normalized by the uniform two-commutator bound. The premise
is the Duhamel step on individual tests, after integrating a finite
polynomial majorant. It does not require c itself to be measurable. -/
theorem exterior_lr_dyson_partial_bound {ι j : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype j]
    (Z : j→Finset ι) (J : j→ℝ) (hJ : ∀a,0≤J a)
    (f : ι→ℝ) (hf : ∀v,0≤f v) (c : Finset ι→ℝ→ℝ)
    (hBase : ∀X t, t∈Icc (0:ℝ) 1→c X t≤1) :
    let W u v := ∑ a,if u∈Z a ∧ v∈Z a then J a else 0
    let Jtot := ∑ a,J a
    (∀n, (∀X t, t∈Icc (0:ℝ) 1→c X t≤exteriorLRDysonPartial W f Jtot X n t) →
      ∀X t, t∈Icc (0:ℝ) 1→c X t≤
        (∑ u∈X,f u)+
        (∑ m∈Finset.range n,exteriorLRTimeCoeff (m+1) t*
          (∑ a,if Disjoint X (Z a) then 0 else J a*
            (∑ v∈Z a,exteriorLRKernelIter W f m v)))+
        exteriorLRTimeCoeff (n+1) t*Jtot^(n+1)) →
    ∀n X t, t∈Icc (0:ℝ) 1→c X t≤exteriorLRDysonPartial W f Jtot X n t := by
  classical
  intro W Jtot hStep n
  have hW (u v : ι) : 0≤W u v := by
    unfold W
    apply Finset.sum_nonneg
    intro a _
    split <;> first | exact hJ _ | exact le_rfl
  induction n with
  | zero =>
    intro X t ht
    simpa [exteriorLRDysonPartial,exteriorLRTimeCoeff] using hBase X t ht
  | succ n ih =>
    intro X t ht
    apply (hStep n ih X t ht).trans
    have hi (m : ℕ) :
        (∑ a,if Disjoint X (Z a) then 0 else J a*
          (∑ v∈Z a,exteriorLRKernelIter W f m v))≤
          ∑ u∈X,exteriorLRKernelIter W f (m+1) u :=
      exterior_lr_incidence_recursion Z J hJ (exteriorLRKernelIter W f m)
        (exterior_lr_kernel_iter_nonneg W f hW hf m) X
    calc
      _ ≤ (∑ u∈X,f u)+
          (∑ m∈Finset.range n,exteriorLRTimeCoeff (m+1) t*
            (∑ u∈X,exteriorLRKernelIter W f (m+1) u))+
          exteriorLRTimeCoeff (n+1) t*Jtot^(n+1) :=
        add_le_add (add_le_add le_rfl (Finset.sum_le_sum (fun m _=>
          mul_le_mul_of_nonneg_left (hi m) (exterior_lr_timeCoeff_nonneg _ ht.1)))) le_rfl
      _ = _ := by
        unfold exteriorLRDysonPartial
        rw [Finset.sum_range_succ']
        simp only [exteriorLRTimeCoeff, exteriorLRKernelIter, pow_zero,Nat.factorial_zero,
          Nat.cast_one,div_one,one_mul,add_comm]

end TFIMCKG
