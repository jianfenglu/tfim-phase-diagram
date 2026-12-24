module

public import TFIMCKG.NewResults.Queries.Consequences
public import TFIMCKG.NewResults.Queries.Shield
public import TFIMCKG.NewResults.Assembly.Strip
public import TFIMCKG.NewResults.Interpolation.Filtered

/-!
# Critical comparison from exponential influence of prescribed rods

This reduction uses the finite transfer throughout, including the
one-site reference filling, discarded samples and the unmarked ratio.
The remaining wall estimate is explicitly separate from the sealed results.
-/

public section
namespace TFIMCKG
open Filter

variable {K g : ℝ}

theorem MeshWallEstimates.positive (h : MeshWallEstimates K g) (hg : 0 < g) :
    MeshPositiveEstimates K g := by
  intro m hm
  obtain ⟨c,A,hc,hA,H⟩ := h m hm
  obtain ⟨t,ht,hd⟩ := exists_mesh_query_radius hc A
  have hbase := tfimPairRatioBound_pos K hg
  refine ⟨t,A * Real.exp (-c*t),c,(1+A)*(tfimPairRatioBound K g + 1),4,by omega,
    by positivity,hd,hc,by positivity,?_⟩
  intro L b hb r hr hL i
  have hf := H L b hb r hr hL i
  have hu := meshSlice_flip_ratio_eventually_le L b K hg hm i
  refine (hf.and_eventually ((eventually_gt_atTop 0).and hu)).mono ?_
  rintro N ⟨hw,hN,hbnd⟩
  refine ⟨?_, (hw r le_rfl (by omega)).flip hg hm hN hc hA hr hbnd⟩
  intro j hj hj'
  exact (hw j hj hj').shell hg hm hN ht hd
    (meshShield b K g _ hg (by positivity) hm hN _ _ t (by omega))

theorem tfim_rod_comparison_from_wall_of_inputs (g : ℝ) (hg : 0 < g)
    (h : MeshWallEstimates (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_from_strip_of_inputs g hg (tfim_filteredStripBounds _ g)
    (tfim_terminalFlipEstimate_of_inputs hg (h.positive hg))

end TFIMCKG
