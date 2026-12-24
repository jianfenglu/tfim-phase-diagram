module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! Finite nonnegative site-kernel recursion for the layered Lieb–Robinson
argument. This is conditional on the scalar interaction and convolution
bounds; it does not assume or conclude a TFIM dynamics theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

def exteriorLRKernelIter {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (f : ι→ℝ) :
    ℕ→ι→ℝ
  | 0 => f
  | n+1 => fun u=>∑ z,W u z*exteriorLRKernelIter W f n z

theorem exterior_lr_kernel_iter_nonneg {ι : Type*} [Fintype ι]
    (W : ι→ι→ℝ) (f : ι→ℝ) (hW : ∀u v,0≤W u v) (hf : ∀v,0≤f v) :
    ∀n u,0≤exteriorLRKernelIter W f n u := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro u
    exact Finset.sum_nonneg (fun z _=>mul_nonneg (hW u z) (ih z))

theorem exterior_lr_kernel_iter_bound {ι : Type*} [Fintype ι]
    (W F : ι→ι→ℝ) (f : ι→ℝ) (I C : ℝ)
    (hW : ∀u v,0≤W u v) (hF : ∀u v,0≤F u v) (hf : ∀v,0≤f v)
    (hI : 0≤I) (hC : 0≤C)
    (hdom : ∀u v,W u v≤I*F u v)
    (hconv : ∀u v,(∑ z,F u z*F z v)≤C*F u v) :
    ∀n u, exteriorLRKernelIter W f (n+1) u ≤
      (I^(n+1)*C^n)*(∑ v,F u v*f v) := by
  intro n
  induction n with
  | zero =>
    intro u
    change (∑ v,W u v*f v)≤(I^1*C^0)*(∑ v,F u v*f v)
    calc
      _ ≤ ∑ v,(I*F u v)*f v :=
        Finset.sum_le_sum (fun v _=>mul_le_mul_of_nonneg_right (hdom u v) (hf v))
      _ = _ := by simp only [mul_assoc, ←Finset.mul_sum, pow_one, pow_zero, mul_one]
  | succ n ih =>
    intro u
    let A := I^(n+1)*C^n
    have hA : 0≤A := mul_nonneg (pow_nonneg hI _) (pow_nonneg hC _)
    change (∑ z,W u z*exteriorLRKernelIter W f (n+1) z)≤_
    calc
      _ ≤ ∑ z,(I*F u z)*(A*(∑ v,F z v*f v)) := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul (hdom u z) (ih z)
          (exterior_lr_kernel_iter_nonneg W f hW hf (n+1) z) (mul_nonneg hI (hF u z))
      _ = ∑ z,∑ v,(I*F u z)*(A*(F z v*f v)) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum,Finset.mul_sum]
      _ = ∑ v,∑ z,(I*F u z)*(A*(F z v*f v)) := Finset.sum_comm
      _ = (I*A)*(∑ v,(∑ z,F u z*F z v)*f v) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ (I*A)*(∑ v,(C*F u v)*f v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _=>
          mul_le_mul_of_nonneg_right (hconv u v) (hf v))) (mul_nonneg hI hA)
      _ = _ := by
        have h : (∑ v,(C*F u v)*f v)=C*(∑ v,F u v*f v) := by
          simp only [mul_assoc,Finset.mul_sum]
        rw [h,←mul_assoc]
        congr 1
        unfold A
        rw [pow_succ I (n+1),pow_succ C n]
        ac_rfl

/-- Overcount a nonempty overlap by the number of possible first vertices.
The right side is exactly the next site-kernel iterate for a nonnegative
site profile. No choice of an optimal commutator test is involved. -/
theorem exterior_lr_incidence_recursion {ι j : Type*} [Fintype ι] [DecidableEq ι] [Fintype j]
    (Z : j→Finset ι) (J : j→ℝ) (hJ : ∀a,0≤J a) (f : ι→ℝ) (hf : ∀v,0≤f v)
    (X : Finset ι) :
    let W u v := ∑ a, if u∈Z a ∧ v∈Z a then J a else 0
    (∑ a, if Disjoint X (Z a) then 0 else J a*(∑ v∈Z a,f v))≤
      ∑ u∈X,∑ v,W u v*f v := by
  classical
  intro W
  let g (a : j) := J a*(∑ v∈Z a,f v)
  have hg (a : j) : 0≤g a := mul_nonneg (hJ a) (Finset.sum_nonneg (fun v _=>hf v))
  have h (a : j) : (if Disjoint X (Z a) then 0 else g a) ≤
      ∑ u∈X, if u∈Z a then g a else 0 := by
    by_cases hd : Disjoint X (Z a)
    · rw [if_pos hd]
      exact Finset.sum_nonneg (fun u _=>by split <;> first | exact hg a | exact le_rfl)
    · rw [if_neg hd]
      obtain ⟨u,huX,huZ⟩ := Finset.not_disjoint_iff.mp hd
      have h₁ := Finset.single_le_sum (f:=fun u=>if u∈Z a then g a else 0)
        (fun u _=>by split <;> first | exact hg a | exact le_rfl) huX
      simpa only [if_pos huZ] using h₁
  calc
    _ ≤ ∑ a,∑ u∈X,if u∈Z a then g a else 0 :=
      Finset.sum_le_sum (fun a _=>h a)
    _ = ∑ u∈X,∑ a,if u∈Z a then g a else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [W,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hu : u∈Z a
      · simp only [if_pos hu,true_and,g,Finset.mul_sum]
        have hEq (v : ι) : (if v∈Z a then J a else 0)*f v =
            if v∈Z a then J a*f v else 0 := by
          split <;> simp_all only [if_pos,if_neg,zero_mul]
        simp only [hu, true_and, hEq]
        simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using
          (Finset.sum_filter (s:=Finset.univ) (p:=fun v=>v∈Z a) (f:=fun v=>J a*f v))
      · simp [hu]

end TFIMCKG
