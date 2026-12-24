module
public import TFIMCKG.DisorderedPhysicalPinnedPhase
public import TFIMCKG.DisorderedSafeSiteChart
/-! A finite volume has only finitely many resampling charts.
The coarse temporal grid size remains fixed while one sufficiently
fine divisible mesh works for every chart and arbitrary path data. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology

theorem disorderedMesh_finite_uniform {A : Type*} [Fintype A] (m : ℕ)
    (P : A→ℕ→Prop)
    (hEach : ∀ a,∃ N₀ : ℕ,∀ n : ℕ,N₀≤m*(n+1)→P a n) :
    ∃ N₀ : ℕ,∀ n : ℕ,N₀≤m*(n+1) → ∀ a,P a n := by
  let threshold (a : A) := (hEach a).choose
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro n hn a
  exact (hEach a).choose_spec n ((Finset.le_sup (f:=threshold) (Finset.mem_univ a)).trans hn)

theorem disorderedMesh_divisible_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ=>m*(n+1)-1) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : n+1≤m*(n+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n+1) (show 1≤m from hm)
  omega

theorem disorderedMesh_texact (m n : ℕ) (hm : 0<m) :
    (((m*(n+1)-1:ℕ):ℝ)+1)⁻¹ = ((m:ℝ)*(n+1))⁻¹ := by
  have hpos : 0<m*(n+1) := Nat.mul_pos hm (Nat.succ_pos _)
  have hn : m*(n+1)-1+1=m*(n+1) := by omega
  have hcast := congrArg (fun a : ℕ=>(a:ℝ)) hn
  push_cast at hcast
  rw [hcast]

end TFIMCKG
