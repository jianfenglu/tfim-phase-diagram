module
public import TFIMCKG.RegionalEntropyEndpoints

/-! The dimension-free vacuum-sector step in Appendix A Lemma 6.1.
All spaces are concrete finite Hilbert spaces and local approximants
are actual tensor products, not just sparsity predicates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Kronecker
variable {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def excitationVectorMass {s : Type*} [Fintype s] (y : s→ℂ) : ℝ := ∑a,‖y a‖^2
def excitationColumnMass {s : Type*} [Fintype s] (K : ι→Matrix s s ℂ) (y : s→ℂ) : ℝ :=
  ∑j,excitationVectorMass ((K j).mulVec y)

/-- The near set is in its reference basis vector; the far coordinates
remain completely arbitrary, with no positivity assumption. -/
def excitationLocalVac (v : n) (ψ : m→ℂ) (z : n×m) : ℂ := if z.1=v then ψ z.2 else 0

omit [DecidableEq m] in
theorem excitationVac_mass (v : n) (ψ : m→ℂ) : excitationVectorMass (excitationLocalVac v ψ)=excitationVectorMass ψ := by
  classical
  simp [excitationVectorMass,excitationLocalVac,Fintype.sum_prod_type,Finset.sum_ite_irrel,apply_ite]

theorem excitationLocalTensor_eval (A : Matrix n n ℂ) (v : n) (ψ : m→ℂ) (z : n×m) :
    (A ⊗ₖ (1 : Matrix m m ℂ)).mulVec (excitationLocalVac v ψ) z=A z.1 v * ψ z.2 := by
  classical
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,excitationLocalVac,
    mul_ite,ite_mul,Finset.sum_ite_irrel]

theorem excitationLocalTensor_mass (A : ι→Matrix n n ℂ) (v : n) (ψ : m→ℂ) :
    excitationColumnMass (fun j=>A j ⊗ₖ (1 : Matrix m m ℂ)) (excitationLocalVac v ψ)=
      (∑j,∑i,‖A j i v‖^2)*excitationVectorMass ψ := by
  simp only [excitationColumnMass,excitationVectorMass,excitationLocalTensor_eval,Fintype.sum_prod_type,
    norm_mul,mul_pow,←Finset.mul_sum,Finset.sum_mul]

private theorem exSquare {z w : ℂ} : ‖z‖^2≤2*‖z-w‖^2+2*‖w‖^2 := by
  have hh := norm_le_norm_sub_add z w
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  nlinarith only [hs,sq_nonneg (‖z-w‖-‖w‖)]

omit [DecidableEq n] in
theorem excitationColumn_diff_triangle (A B : ι→Matrix n n ℂ) (y : n→ℂ) :
    excitationColumnMass A y≤2*excitationColumnMass (fun j=>A j-B j) y+2*excitationColumnMass B y := by
  simp only [excitationColumnMass,excitationVectorMass,Matrix.sub_mulVec,Pi.sub_apply,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro i _
  exact exSquare

/-- If the true column annihilates the global product vacuum and is within
ε of an exactly local column, its norm on the *whole* locally vacuum
subspace is at most 2ε. This is the nontrivial 2e(w) estimate of (6.1),
including arbitrary remote vectors and all column components jointly. -/
theorem excitationColumn_nearVac (K : ι→Matrix (n×m) (n×m) ℂ) (A : ι→Matrix n n ℂ)
    (v : n) (v' : m) (ε : ℝ)
    (hΩ : ∀j,(K j).mulVec (excitationLocalVac v (Pi.single v' 1))=0)
    (hcut : ∀y,excitationColumnMass (fun j=>K j-(A j ⊗ₖ (1 : Matrix m m ℂ))) y≤ε^2*excitationVectorMass y)
    (ψ : m→ℂ) :
    excitationColumnMass K (excitationLocalVac v ψ)≤4*ε^2*excitationVectorMass ψ := by
  classical
  let B (j : ι) := A j ⊗ₖ (1 : Matrix m m ℂ)
  let Ω := excitationLocalVac v (Pi.single v' (1:ℂ))
  have hunit : excitationVectorMass (Pi.single v' (1:ℂ))=1 := by
    simp [excitationVectorMass,Pi.single_apply,apply_ite]
  have hneg (j : ι) : (K j-B j).mulVec Ω= -(B j).mulVec Ω := by rw [Matrix.sub_mulVec,hΩ j,zero_sub]
  have hmass (x : n×m→ℂ) : excitationVectorMass (-x)=excitationVectorMass x := by simp [excitationVectorMass]
  have hloc : (∑j,∑i,‖A j i v‖^2)≤ ε^2 := by
    have h := hcut Ω
    change excitationColumnMass (fun j=>K j-B j) Ω ≤ _ at h
    have he : excitationColumnMass (fun j=>K j-B j) Ω=excitationColumnMass B Ω := by
      simp only [excitationColumnMass,hneg,hmass]
    rw [he] at h
    change excitationColumnMass (fun j=>A j ⊗ₖ (1 : Matrix m m ℂ)) (excitationLocalVac v (Pi.single v' 1)) ≤
      ε^2*excitationVectorMass (excitationLocalVac v (Pi.single v' 1)) at h
    rwa [excitationLocalTensor_mass,excitationVac_mass,hunit,mul_one,mul_one] at h
  have h1 := hcut (excitationLocalVac v ψ)
  rw [excitationVac_mass] at h1
  have hψ : 0≤excitationVectorMass ψ := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h2 : excitationColumnMass B (excitationLocalVac v ψ)≤ε^2*excitationVectorMass ψ :=
    (excitationLocalTensor_mass A v ψ).le.trans (mul_le_mul_of_nonneg_right hloc hψ)
  exact (excitationColumn_diff_triangle K B _).trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2))).trans_eq (by ring))

end TFIMCKG
