module

public import TFIMCKG.NewResults.Paths.MarkCost
public import TFIMCKG.NewResults.Paths.Slice
import TFIMCKG.NewResults.Paths.Derivative
import TFIMCKG.NewResults.Paths.Dressed

/-! Uniform cost of a recorded short segment, L5895–5901. The threshold
for the step size can depend on the whole finite square. The constants
in the variation bound depend only on the field and the short time. -/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {L : ℕ} {K g s : ℝ}

abbrev tfimMeshMark (b : Boundary) (K g s : ℝ) (B : Finset (Site L)) (N : ℕ) :
    MeshRecord B N → SpinCutMatrix (Site L) :=
  meshMark B (exp (s • hamiltonian L b K g)) (meshSlice L b K g (s/N))

private theorem mesh_cost_budget {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (g : ℝ) (k : ℕ) :
    2^k * Real.exp ((4 * |g| * k + 1) * s) ≤ 2 * Real.exp ((1 + 4 * |g| * s) * k) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he : Real.exp s ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval hs.le (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 k)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    show k * 1 + (4 * |g| * k + 1) * s = s + (1 + 4 * |g| * s) * k by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

theorem tfim_meshMark_bound (b : Boundary) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hsmall : 10 * max |K| |g| * |s| ≤ 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (Site L),
      (∑ w, ‖tfimMeshMark b K g s B N w‖) ≤
        2 * Real.exp ((1 + 4 * |g| * s) * B.card) := by
  refine eventually_all.mpr fun B => ?_
  let Q := hamiltonian L b K g
  let F := fun (h : ℝ) a => meshMask B a (meshSlice L b K g h)
  obtain ⟨A,h0,hc,hd,ha⟩ := meshSlice_exists_deriv B b hs.le hsmall
  have H := dressedStep_eventually Q F A hs.le h0 hc hd ha
  have ht : Tendsto (fun N : ℕ => s / (N:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat s,?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_pos hs (by exact_mod_cast hN)
  filter_upwards [ht.eventually H, eventually_gt_atTop 0] with N h hN
  have hn : (N:ℝ) * (s / N) = s := mul_div_cancel₀ _ (by exact_mod_cast hN.ne')
  have hb := meshMark_cost B Q (meshSlice L b K g (s / N)) (by positivity) h N hn.le
  rw [hn, ← Real.exp_nat_mul,
    show (N:ℝ) * ((4 * |g| * B.card + 1) * (s/N)) =
      (4 * |g| * B.card + 1) * s by rw [mul_left_comm, hn]] at hb
  exact hb.trans (mesh_cost_budget hs hs' g B.card)

end TFIMCKG
