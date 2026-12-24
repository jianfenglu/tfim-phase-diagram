module
public import TFIMCKG.BoundedChebyshevExpansion
public import TFIMCKG.PhysicalFilterVacuum
public import TFIMCKG.CriticalChebyshevFilter
/-! # Equation (13) for the actual normalized critical Chebyshev filter
All bounded degree-m filters preserve the separated two-point signal, and have
controlled leakage onto the original Gibbs vector, with explicit finite costs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial Finset
variable {L r : ℕ}

theorem shifted_polynomial_read_error (M : TFIMCellOp L) (A Y : TFIMCellHilbert L)
    (P : ℝ[X]) (m : ℕ) (D : ℝ) (hd : P.natDegree≤m) (h1 : P.eval 1=1)
    (hb : ∀ t∈Set.Icc (0:ℝ) 1, |P.eval t|≤1)
    (hj : ∀j≤m, ‖inner ℂ A ((aeval (2*M-1) (Chebyshev.T ℤ (j:ℤ))) Y)-inner ℂ A Y‖≤D) :
    ‖inner ℂ A ((aeval M P) Y)-inner ℂ A Y‖≤2*(m+1)*D := by
  obtain ⟨c,hc,hs,hbnd⟩ := bounded_shifted_chebyshev_expansion P m hd h1 hb
  let G := fun j : ℕ => aeval (2*M-1) (Chebyshev.T ℤ (j:ℤ))
  have hcast (j : ℕ) : aeval (2*M-1) (Chebyshev.T ℝ (j:ℤ))=G j := by
    symm
    simpa only [Chebyshev.map_T] using aeval_eq_aeval_map (φ:=Int.castRingHom ℝ) (by ext; simp)
      (Chebyshev.T ℤ (j:ℤ)) (2*M-1)
  have hre : aeval M P=∑j∈range (m+1),c j • G j := by
    rw [hc,map_sum]; apply Finset.sum_congr rfl; intro j _
    rw [map_smul,aeval_comp,map_sub,map_mul,aeval_C,aeval_X,map_one]
    rw [map_ofNat,hcast]
  let u := inner ℂ A Y
  have hs' : ∑j∈range (m+1),(c j:ℂ)*u = u := by rw [←sum_mul,←Complex.ofReal_sum,hs]; simp
  have hform : inner ℂ A ((aeval M P) Y)-u =
      ∑j∈range (m+1),(c j:ℂ)*(inner ℂ A (G j Y)-u) := by
    rw [hre,_root_.sum_apply,inner_sum]
    simp_rw [smul_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,mul_sub]
    rw [Finset.sum_sub_distrib,hs']; rfl
  change ‖inner ℂ A ((aeval M P) Y)-u‖≤_
  rw [hform]
  calc
    _ ≤ ∑j∈range (m+1),‖(c j:ℂ)*(inner ℂ A (G j Y)-u)‖ := norm_sum_le ..
    _ ≤ ∑_j∈range (m+1),(2*D) := by
      apply Finset.sum_le_sum; intro j hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hbnd j hi) (hj j (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring
end TFIMCKG
