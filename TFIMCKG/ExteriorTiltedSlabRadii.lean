module
public import TFIMCKG.ExteriorTiltedPhysicalSlabSupport
public import TFIMCKG.ExteriorTiltedLogClock
public import TFIMCKG.DisorderedManuscriptSources

/-! Concrete radius choices for Prop. 6.4. All balls in this repository
are open, so the integer floor and the extra bond endpoint are paid
explicitly. The same date-independent geometry works on open and periodic
graphs, including when a collar saturates the finite graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

theorem exterior_tilted_slab_concrete_radii (R ρ ell dist : ℕ)
    (hR : 80≤R) (hρ : R≤2*ρ) (hℓ : 16*(ell+1)≤R) :
    0<R/40 ∧ 2*(R/40)≤R/8 ∧ R/8≤ρ ∧
      ell+1≤ρ ∧ 4*(2*(ell+1))≤R ∧
      (if 2*dist≤ρ then dist+R/8≤ρ
       else R/8+(ell+1)≤dist ∧ R/8+1≤dist) := by
  by_cases hn : 2*dist≤ρ
  · simp only [hn,ite_true]
    omega
  · simp only [hn,ite_false]
    omega

theorem exterior_tilted_log_clock_nat_geometry (A : ℝ) :
    ∃ R₀ : ℕ, ∀R≥R₀, 80≤R ∧ 16*(exteriorTiltLogRadius A (R:ℝ)+1)≤R := by
  have he := exterior_tilt_log_radius_eventually_clear A 16 1 (by norm_num) (by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  refine ⟨max 80 ⌈a⌉₊,?_⟩
  intro R hR
  have haR : a≤(R:ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right 80 ⌈a⌉₊).trans hR)
  refine ⟨(le_max_left 80 ⌈a⌉₊).trans hR,?_⟩
  have h := ha (R:ℝ) haR
  rw [one_mul] at h
  exact_mod_cast h

theorem exterior_tilted_far_active_label_support (i : Site L)
    (r : ℕ) (j : CutTermLabel L b) (x : Site L) (hx : x∈cutTermSupport j)
    (hFar : r+1≤(tfimCutGraph L b).dist i x)
    (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (cutTermSupport j:Set (Site L))) :
    X∈spinCutAlgebra ((spinLightConeBall b i r:Set (Site L))ᶜ) := by
  apply exterior_spinCut_mono _ hX
  intro y hy hY
  have hy₁ := (mem_spinLightConeBall_iff_dist b i y r).mp hY
  have hy₂ := exterior_tilt_cutTerm_diameter b j y x hy hx
  have hy₃ := (tfimCutGraph_reachable b i y).dist_triangle_left x
  omega

theorem exterior_tilted_inactive_anchor_far (i : Site L) (ρ : ℕ)
    (j : CutTermLabel L b) (x : Site L) (hx : x∈cutTermSupport j)
    (hI : j∉exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)) :
    ρ≤(tfimCutGraph L b).dist i x := by
  by_contra! hp
  exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,
    (mem_spinLightConeBall_iff_dist b i x ρ).mpr hp,hx⟩)

theorem exterior_tilted_manuscript_copy_phys_support (K g : ℝ) (m : ℕ)
    (j : DisorderedManuscriptSourceLabel L b m) (u : ℝ) :
    disorderedManuscriptSource K g m j u∈spinCutAlgebra (cutTermSupport j.1:Set (Site L)) := by
  unfold disorderedManuscriptSource
  exact cutTerm_mem_support _ _ _

end TFIMCKG
