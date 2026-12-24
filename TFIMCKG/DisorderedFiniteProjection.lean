module
public import TFIMCKG.DisorderedFiniteMarkov
/-! Stochastic kernels presented as finite choices, and exact projection
of a stationary law through kernel marginal identities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {S T C : Type*} [Fintype S] [Fintype T] [Fintype C]

def disorderedFiniteMarginal (p : S→ℝ) (f : S→T) (y : T) : ℝ :=
  ∑ x,if f x=y then p x else 0

def disorderedChoicesKernel (W : S→C→ℝ) (step : S→C→S) (x y : S) : ℝ :=
  disorderedFiniteMarginal (W x) (step x) y

theorem disorderedFiniteMarginal_law {p : S→ℝ} (hp : disorderedFiniteLaw p) (f : S→T) :
    disorderedFiniteLaw (disorderedFiniteMarginal p f) := by
  constructor
  · intro y
    exact Finset.sum_nonneg (fun x _=>by split <;> first | exact hp.1 x | exact le_rfl)
  · unfold disorderedFiniteMarginal
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact hp.2

theorem disorderedFiniteMarginal_comp {U : Type*} [Fintype U] (p : S→ℝ)
    (f : S→T) (g : T→U) (z : U) :
    disorderedFiniteMarginal (disorderedFiniteMarginal p f) g z =
      disorderedFiniteMarginal p (g ∘ f) z := by
  unfold disorderedFiniteMarginal
  have hD (y : T) : (if g y=z then ∑ x,if f x=y then p x else 0 else 0) =
      ∑ x,if g y=z ∧ f x=y then p x else 0 := by
    by_cases hy : g y=z <;> simp [hy]
  simp_rw [hD]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h (y : T) : (if g y=z ∧ f x=y then p x else 0) =
      if f x=y then (if g (f x)=z then p x else 0) else 0 := by
    by_cases he : f x=y <;> simp [he]
  simp_rw [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem disorderedFinitePush_marginal (K : S→S→ℝ) (P : T→T→ℝ) (f : S→T)
    (hP : ∀ x y, disorderedFiniteMarginal (K x) f y=P (f x) y)
    (q : S→ℝ) :
    disorderedFiniteMarginal (disorderedFinitePush K q) f =
      disorderedFinitePush P (disorderedFiniteMarginal q f) := by
  funext y
  unfold disorderedFinitePush disorderedFiniteMarginal
  have hA : (∑ u, if f u=y then ∑ x,q x*K x u else 0) =
      ∑ x,q x*(∑ u,if f u=y then K x u else 0) := by
    have h (u : S) : (if f u=y then ∑ x,q x*K x u else 0) =
       ∑ x,if f u=y then q x*K x u else 0 := by by_cases h : f u=y <;> simp [h]
    simp_rw [h,Finset.mul_sum,mul_ite,mul_zero]
    exact Finset.sum_comm
  rw [hA]
  change (∑ x,q x*disorderedFiniteMarginal (K x) f y) = _
  simp_rw [hP]
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h (u : T) : (if f x=u then q x*P u y else 0) =
      if f x=u then q x*P (f x) y else 0 := by split_ifs with h <;> simp [h]
  simp_rw [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end TFIMCKG
