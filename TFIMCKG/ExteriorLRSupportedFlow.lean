module
public import TFIMCKG.ExteriorLROperatorStep
public import TFIMCKG.ExteriorLRDysonLimit
public import TFIMCKG.ExteriorLROverlap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Glue from the actual doubled support algebra to the matrix Heisenberg
Dyson recursion. The scalar kernel hypotheses are kept explicit and can
be discharged by the actual open/periodic TFIM shell bounds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {ι j : Type*} [Fintype ι] [DecidableEq ι] [Fintype j]

abbrev ExteriorLRDoubledMatrix (ι : Type*) [Fintype ι] :=
  Matrix (SpinConfig ι×SpinConfig ι) (SpinConfig ι×SpinConfig ι) ℂ

def exteriorLRMatrixMap (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ExteriorLRDoubledMatrix ι≃⋆ₐ[ℂ](ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι) :=
  Matrix.toEuclideanCLM

theorem exterior_lr_matrix_map_norm (M : ExteriorLRDoubledMatrix ι) :
    ‖exteriorLRMatrixMap ι M‖=‖M‖ :=
  (Matrix.cstar_norm_def M).symm

private theorem exterior_lr_finset_disjoint_coe (X Y : Finset ι) :
    Disjoint (X:Set ι) (Y:Set ι) ↔ Disjoint X Y := by
  exact Finset.disjoint_coe

private theorem exterior_lr_matrix_overlaps
    (X : Finset ι) (Z : j→Finset ι) (A : ExteriorLRDoubledMatrix ι)
    (Φ : j→ExteriorLRDoubledMatrix ι)
    (hA : exteriorDoubledLocalCLM (X:Set ι) (exteriorLRMatrixMap ι A))
    (hΦ : ∀a,exteriorDoubledLocalCLM (Z a:Set ι) (exteriorLRMatrixMap ι (Φ a))) :
    exteriorLRComm A (∑ a,Φ a)=exteriorLRComm A (∑ a,if Disjoint X (Z a) then 0 else Φ a) := by
  classical
  let e := exteriorLRMatrixMap ι
  have he := exterior_lr_exact_overlap_sum (X:Set ι) (fun a=>(Z a:Set ι))
    (e A) (fun a=>e (Φ a)) hA hΦ
  apply e.injective
  change e (exteriorLRComm A (∑ a,Φ a))=e (exteriorLRComm A (∑ a,if Disjoint X (Z a) then 0 else Φ a))
  have hAll : e (∑ a,Φ a)=∑ a,e (Φ a) := map_sum e _ _
  have hFil : e (∑ a,if Disjoint X (Z a) then 0 else Φ a)=
      ∑ a,if Disjoint X (Z a) then 0 else e (Φ a) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : Disjoint X (Z a)
    · rw [if_pos ha,if_pos ha,map_zero]
    · rw [if_neg ha,if_neg ha]
  unfold exteriorLRComm
  rw [map_sub e,map_sub e,map_mul e,map_mul e,map_mul e,map_mul e,hAll,hFil]
  simpa only [exterior_lr_finset_disjoint_coe] using he

private theorem exterior_lr_initial_matrix_commutator
    (X Y : Finset ι) (A B : ExteriorLRDoubledMatrix ι)
    (hA : exteriorDoubledLocalCLM (X:Set ι) (exteriorLRMatrixMap ι A))
    (hB : exteriorDoubledLocalCLM (Y:Set ι) (exteriorLRMatrixMap ι B)) :
    ‖exteriorLRComm A B‖≤(2*‖A‖*‖B‖)*(∑ u∈X,if u∈Y then (1:ℝ) else 0) := by
  by_cases h : Disjoint X Y
  · have hc := exterior_lr_doubled_local_disjoint_commute
      ((exterior_lr_finset_disjoint_coe X Y).mpr h) hA hB
    have hEq : A*B=B*A := (exteriorLRMatrixMap ι).injective (by
      rw [map_mul,map_mul]
      exact hc.eq)
    simp only [exteriorLRComm,hEq,sub_self,norm_zero]
    positivity
  · obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp h
    have hsum : (1:ℝ)≤∑ v∈X,if v∈Y then 1 else 0 := by
      simpa only [if_pos hv] using Finset.single_le_sum
        (f:=fun v=>if v∈Y then (1:ℝ) else 0)
        (fun v _=>by split <;> norm_num) hu
    exact (exterior_lr_comm_norm A B).trans
      (le_mul_of_one_le_right (by positivity) hsum)

set_option maxHeartbeats 1600000 in
theorem exterior_lr_supported_matrix_flow_kernel
    (U T : ℝ→ExteriorLRDoubledMatrix ι) (Φ : j→ℝ→ExteriorLRDoubledMatrix ι)
    (Z : j→Finset ι) (J : j→ℝ) (hJ : ∀a,0≤J a)
    (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1)
    (hSum : ∀s∈Icc (0:ℝ) 1,T s=∑a,Φ a s)
    (hΦc : ∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1))
    (hΦs : ∀a,∀s∈Icc (0:ℝ) 1,(Φ a s)ᴴ=-Φ a s)
    (hΦn : ∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤J a)
    (hΦloc : ∀a,∀s∈Icc (0:ℝ) 1,
      exteriorDoubledLocalCLM (Z a:Set ι) (exteriorLRMatrixMap ι (Φ a s)))
    (F : ι→ι→ℝ) (I C : ℝ) (hI : 0≤I) (hC : 1≤C) (hF : ∀u v,0≤F u v)
    (hDom : ∀u v,(∑ a,if u∈Z a ∧ v∈Z a then J a else 0)≤I*F u v)
    (hConv : ∀u v,(∑ w,F u w*F w v)≤C*F u v)
    (X Y : Finset ι) (hXY : Disjoint X Y) (A B : ExteriorLRDoubledMatrix ι)
    (hA : exteriorDoubledLocalCLM (X:Set ι) (exteriorLRMatrixMap ι A))
    (hB : exteriorDoubledLocalCLM (Y:Set ι) (exteriorLRMatrixMap ι B))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖exteriorLRComm (exteriorLRHeis (U t) A) B‖≤
      (2*‖A‖*‖B‖)*(Real.exp (2*t*I*C)*(∑ u∈X,∑v∈Y,F u v)) := by
  classical
  let W u v := ∑ a,if u∈Z a ∧ v∈Z a then J a else 0
  let K := ∑ a,J a
  let f (v : ι) : ℝ := if v∈Y then 1 else 0
  let P := exteriorLRDysonPartial W f K
  have hf (v : ι) : 0≤f v := by unfold f; split <;> norm_num
  have hW (u v : ι) : 0≤W u v := by
    unfold W; apply Finset.sum_nonneg; intro a _; split <;> first | exact hJ _ | exact le_rfl
  have hK : 0≤K := Finset.sum_nonneg (fun a _=>hJ a)
  have hT (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (T s)ᴴ=-T s := by
    rw [hSum s hs,Matrix.conjTranspose_sum,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun a _=>hΦs a s hs)
  have hPpos (X : Finset ι) (n : ℕ) (t : ℝ) (ht : 0≤t) : 0≤P X n t := by
    unfold P exteriorLRDysonPartial
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m _
      exact mul_nonneg (exterior_lr_timeCoeff_nonneg m ht)
        (Finset.sum_nonneg (fun u _=>exterior_lr_kernel_iter_nonneg W f hW hf m u))
    · exact mul_nonneg (exterior_lr_timeCoeff_nonneg n ht) (pow_nonneg hK _)
  have hFull (N : ℕ) : ∀ (S : Finset ι) (D : ExteriorLRDoubledMatrix ι),
      exteriorDoubledLocalCLM (S:Set ι) (exteriorLRMatrixMap ι D) →
      ∀s∈Icc (0:ℝ) 1,
        ‖exteriorLRComm (exteriorLRHeis (U s) D) B‖≤(2*‖D‖*‖B‖)*P S N s := by
    induction N with
    | zero =>
      intro S D hd s hs
      have hh := exterior_lr_comm_norm (exteriorLRHeis (U s) D) B
      unfold exteriorLRHeis at hh
      rw [exterior_lr_unitary_conjugation_norm _ _ (hUnit s hs).1] at hh
      simpa [P,exteriorLRDysonPartial,exteriorLRTimeCoeff,exteriorLRHeis] using hh
    | succ N ih =>
      intro S D hd s hs
      let p m a := ∑v∈Z a,exteriorLRKernelIter W f m v
      have hLoc (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : exteriorLRComm D (T r)=
          exteriorLRComm D (∑a,if Disjoint S (Z a) then 0 else Φ a r) := by
        rw [hSum r hr]
        exact exterior_lr_matrix_overlaps S Z D (fun a=>Φ a r) hd (fun a=>hΦloc a r hr)
      have hPrev (a : j) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
          ‖exteriorLRComm (exteriorLRHeis (U r) (Φ a r)) B‖≤
            2*J a*‖B‖*P (Z a) N r := by
        apply (ih (Z a) (Φ a r) (hΦloc a r hr) r hr).trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΦn a r hr) (by norm_num)) (norm_nonneg _))
          (hPpos (Z a) N r hr.1)
      have hStep := exterior_lr_matrix_integrated_dyson_step U T Φ S Z J hJ D B hU0 hU
        hUnit hT hΦc hΦs hLoc p N K hK le_rfl hPrev hs
      apply hStep.trans
      have hinit := exterior_lr_initial_matrix_commutator S Y D B hd hB
      have hi (m : ℕ) :
         (∑ a,exteriorLRIncludedStrength S Z J a*p m a)≤
          ∑ u∈S,exteriorLRKernelIter W f (m+1) u := by
        have he := exterior_lr_incidence_recursion Z J hJ (exteriorLRKernelIter W f m)
          (exterior_lr_kernel_iter_nonneg W f hW hf m) S
        simp only [p,exteriorLRIncludedStrength,ite_mul,zero_mul,exteriorLRKernelIter,W]
        exact he
      calc
        _ ≤ (2*‖D‖*‖B‖)*(∑ u∈S,f u)+(2*‖D‖*‖B‖)*
            ((∑ m∈Finset.range N,exteriorLRTimeCoeff (m+1) s*
              (∑ u∈S,exteriorLRKernelIter W f (m+1) u))+
              exteriorLRTimeCoeff (N+1) s*K^(N+1)) :=
          add_le_add hinit (mul_le_mul_of_nonneg_left (add_le_add
            (Finset.sum_le_sum (fun m _=>mul_le_mul_of_nonneg_left (hi m)
              (exterior_lr_timeCoeff_nonneg _ hs.1))) le_rfl) (by positivity))
        _ = _ := by
          unfold P exteriorLRDysonPartial
          rw [Finset.sum_range_succ']
          simp only [exteriorLRTimeCoeff,exteriorLRKernelIter,pow_zero,Nat.factorial_zero,
            Nat.cast_one,div_one,one_mul]
          ring
  exact exterior_lr_dyson_partial_limit W F X Y I C K t (2*‖A‖*‖B‖) _
    (by positivity) hK ht.1 hI hC hW hF hDom hConv hXY
    (fun N=>hFull N X A hA t ht)

end TFIMCKG
