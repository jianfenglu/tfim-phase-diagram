module
public import TFIMCKG.Unconditional.Agreement.SquareDensity
public import Mathlib.Order.Filter.Curry

/-! Normalize the total number of spatial bridges by area. A single refining
ultrafilter samples the radius and mesh, with the mesh limit taken first.
The pressure estimate orders the limiting means at any two distinct positive
couplings. Consequently at most countably many can have a positive gap. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open Filter
open scoped Classical Topology

theorem radiusMesh_neBot : NeBot ((atTop : Filter ℕ).curry (atTop : Filter ℕ)) := by
  rw [← frequently_true_iff_neBot, frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (Eventually.of_forall fun _ => trivial).frequently).frequently

/-- A common refinement of the iterated volume and mesh limits. -/
def sample : Ultrafilter (ℕ × ℕ) := @Ultrafilter.of _ (atTop.curry atTop) radiusMesh_neBot

theorem sample_le : (sample : Filter (ℕ × ℕ)) ≤ atTop.curry atTop := by
  have := radiusMesh_neBot
  exact Ultrafilter.of_le _

theorem eventually_sample {P : ℕ × ℕ → Prop} (h : ∀ᶠ R in atTop, ∀ᶠ M in atTop, P (R,M)) :
    ∀ᶠ x in (sample : Filter (ℕ × ℕ)), P x :=
  sample_le (eventually_curry_iff.mpr h)

theorem radius_tendsto : Tendsto Prod.fst (sample : Filter (ℕ × ℕ)) atTop :=
  tendsto_fst.mono_left (sample_le.trans curry_le_prod)

theorem sample_tendsto {f : ℕ × ℕ → ℝ} {z : ℕ → ℝ} {x : ℝ}
    (hm : ∀ᶠ R in atTop, Tendsto (fun M => f (R,M)) atTop (𝓝 (z R)))
    (hr : Tendsto z atTop (𝓝 x)) :
    Tendsto f (sample : Filter (ℕ × ℕ)) (𝓝 x) := by
  refine tendsto_order.2 ⟨fun a ha => eventually_sample ?_, fun b hb => eventually_sample ?_⟩
  · filter_upwards [hm, hr.eventually_const_lt ha] with R hM hR
    exact hM.eventually_const_lt hR
  · filter_upwards [hm, hr.eventually_lt_const hb] with R hM hR
    exact hM.eventually_lt_const hR

private theorem density_tendsto (P : ∀ R : ℕ, Set (Site (2*R+1))) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ z : ℝ, Tendsto (fun x : ℕ × ℕ => density x.1 x.2 (P x.1) K g)
      (sample : Filter (ℕ × ℕ)) (𝓝 z) := by
  let f : ℕ × ℕ → ℝ := fun x => density x.1 x.2 (P x.1) K g
  have h : Set.Icc 0 (16*K) ∈ sample.map f := Ultrafilter.mem_map.mpr
    (Eventually.of_forall fun x => density_mem x.1 x.2 (P x.1) hK hg)
  obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨z, hz⟩

private theorem countable_gaps (F W : ℝ → ℝ)
    (h : ∀ K L, 0 < K → K < L → W K ≤ F L) :
    {K | 0 < K ∧ F K < W K}.Countable := by
  let I (K : ℝ) := Set.Ioo (F K) (W K)
  have hd : {K | 0 < K ∧ F K < W K}.PairwiseDisjoint I := by
    intro K hK L hL hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact (not_lt_of_ge (h K L hK.1 hl)) (hy.1.trans hx.2)
    · exact (not_lt_of_ge (h L K hL.1 hl)) (hx.1.trans hy.2)
  exact hd.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ hK => Set.nonempty_Ioo.mpr hK.2)

/-- Area-normalized excess bridge count caused by pinning the outermost rods. -/
def densityGap (K g : ℝ) (x : ℕ × ℕ) : ℝ :=
  density x.1 x.2 {v | criticalBoxBoundary x.1 v} K g - density x.1 x.2 ∅ K g

theorem densityGap_nonneg {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (x : ℕ × ℕ) :
    0 ≤ densityGap K g x :=
  sub_nonneg.mpr (density_mono _ _ _ hK hg)

/-- At every positive coupling outside a single countable set the excess
mean density tends to zero along the common volume and mesh refinement. -/
theorem densityGap_countable {g : ℝ} (hg : 0 < g) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ K, 0 < K → K ∉ S →
      Tendsto (densityGap K g) (sample : Filter (ℕ × ℕ)) (𝓝 0) := by
  choose F hF using fun K (hK : 0 ≤ K) => density_tendsto (fun _ => ∅) hK hg
  choose W hW using fun K (hK : 0 ≤ K) =>
    density_tendsto (fun R => {x | criticalBoxBoundary R x}) hK hg
  let f : ℝ → ℝ := fun K => if h : 0 ≤ K then F K h else 0
  let w : ℝ → ℝ := fun K => if h : 0 ≤ K then W K h else 0
  have h (K L : ℝ) (hK : 0 < K) (hKL : K < L) : w K ≤ f L := by
    have hL := hK.trans hKL
    simp only [w, f, dite_eq_left hK.le, dite_eq_left hL.le]
    let c := 8*(Real.log 2 + 2*g)/(Real.log L - Real.log K)
    have ht : Tendsto (fun x : ℕ × ℕ => c / ((x.1:ℝ)+1)) (sample : Filter (ℕ × ℕ)) (𝓝 0) := by
      have hfar : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop (hfar.comp radius_tendsto)
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto' ((hW K hK.le).sub (hF L hL.le)) ht
      fun x => density_sub_le x.1 x.2 hK hKL hg)
  refine ⟨_, countable_gaps f w h, ?_⟩
  intro K hK hgood
  have ha : w K ≤ f K := le_of_not_gt fun he => hgood ⟨hK, he⟩
  simp only [w, f, dite_eq_left hK.le] at ha
  have hb := le_of_tendsto_of_tendsto' (hF K hK.le) (hW K hK.le)
    (fun x => density_mono x.1 x.2 _ hK.le hg)
  have ht := (hW K hK.le).sub (hF K hK.le)
  rw [sub_eq_zero.mpr (ha.antisymm hb)] at ht
  exact ht

end TFIMCKG.Agreement
