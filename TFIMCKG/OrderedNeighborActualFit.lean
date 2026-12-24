module
public import TFIMCKG.OrderedTrotterSupMetric

/-! Choose the actual common collar before r and b. If the two
measured cores are within two block widths of the rounded center,
it contains every dyadic collar of radius 2As at s<12b, each
fixed seed neighborhood after b is large, and every small cluster. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedNeighborActualFit_arithmetic
    (A A₀ b r R s : ℕ) (hA : 1≤A) (hA₀ : 24*A+4≤A₀)
    (hR : R≤b) (hr : r≤b) (hs : s≤12*b) :
    2*b+2*A*s≤A₀*b ∧ 2*b+R≤A₀*b ∧ 2*b+2*r≤A₀*b := by
  have hA₁ := Nat.mul_le_mul_left (2*A) hs
  have hA₂ := Nat.mul_le_mul_right b hA₀
  have hA₃ : 2*A*(12*b)=24*A*b := by ring
  have hA₄ : (24*A+4)*b=24*A*b+4*b := by ring
  have hA₅ : 4*b≤(24*A+4)*b := Nat.mul_le_mul_right b (by omega)
  omega

theorem orderedNeighborActualFit_radial
    {V : Type*} (dist : V→V→ℕ) (hTri : ∀ x y z,dist x z≤dist x y+dist y z)
    (A A₀ b r R s : ℕ) (hA : 1≤A) (hA₀ : 24*A+4≤A₀)
    (hR : R≤b) (hr : r≤b) (hs : s≤12*b)
    {x z : V} (hx : dist z x≤2*b) :
    {y | dist x y≤2*A*s}⊆{y | dist z y≤A₀*b} ∧
    {y | dist x y≤R}⊆{y | dist z y≤A₀*b} ∧
    {y | dist x y<2*r}⊆{y | dist z y≤A₀*b} := by
  obtain ⟨hd,hR',hSmall⟩ := orderedNeighborActualFit_arithmetic A A₀ b r R s hA hA₀ hR hr hs
  exact ⟨fun y hy=>(hTri z x y).trans ((Nat.add_le_add hx hy).trans hd),
    fun y hy=>(hTri z x y).trans ((Nat.add_le_add hx hy).trans hR'),
    fun y hy=>(hTri z x y).trans ((Nat.add_le_add hx hy.le).trans hSmall)⟩

end TFIMCKG
