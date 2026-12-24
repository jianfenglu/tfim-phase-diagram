module

public import TFIMCKG.NewResults.Contacts.Mass

/-!
# Errors in the mesh, height, and aspect limits

Appendix J.3.1. The overload threshold is chosen for large aspect.
Then, with that aspect fixed, take a height sequence for which the
physical free ratio tends to one. At each height the seam tolerance
is uniform over all sufficiently fine time meshes.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology

theorem contact_load_error {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-2 * (k:ℝ) / 2) ≤ 1 / 2000000 ∧
      Real.exp (-2 * (k:ℝ) / 2) ≤ c / (k:ℝ)^2 / 4 := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h
  filter_upwards [eventually_gt_atTop 0,he.eventually (ge_mem_nhds (by norm_num :
      (0:ℝ) < 1/2000000)),hp.eventually (ge_mem_nhds (by positivity : 0 < c / 4))]
      with k hk h₁ h₂
  rw [show -2 * (k:ℝ) / 2 = -(k:ℝ) by ring]
  refine ⟨h₁,?_⟩
  rw [div_right_comm,le_div_iff₀' (by positivity)]
  exact h₂

theorem contact_height_error {H : ℕ → ℕ} {k : ℕ} (hk : 1 < k)
    (hH : Tendsto H atTop atTop) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ i : ℕ in atTop, 4000000 * Real.exp (B*k) * (4*ε i + 4/((H i*k:ℕ):ℝ)) ≤ 2 ∧
      2*ε i ≤ q / 4 := by
  have hw : Tendsto (fun i => ((H i*k:ℕ):ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun i => Nat.le_mul_of_pos_right _ (by omega : 0 < k)) hH)
  have h₁ := ((hε.const_mul 4).add (hw.const_div_atTop 4)).const_mul (4000000 * Real.exp (B*k))
  have h₂ := hε.const_mul 2
  simp only [mul_zero,add_zero] at h₁ h₂
  exact (h₁.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2))).and
    (h₂.eventually (ge_mem_nhds (by positivity : 0 < q / 4)))

theorem contact_mesh_error (K g : ℝ) (hg : 0 < g) (w h : ℕ) :
    ∀ᶠ M : ℕ in atTop, seamTolerance (Real.exp (-seamLoss K g 0 M w h)) h ≤
      2 * seamTolerance (Real.exp (-thermalSeamLoss K g 0 w h)) h := by
  have hd := (seamLoss_tendsto K g 0 hg w h).neg.rexp
  have he : Tendsto (fun M => seamTolerance (Real.exp (-seamLoss K g 0 M w h)) h)
      atTop (𝓝 (seamTolerance (Real.exp (-thermalSeamLoss K g 0 w h)) h)) :=
    ((((hd.const_sub 1).const_mul 2).div hd (Real.exp_pos _).ne').sqrt).add_const _
  exact he.eventually (ge_mem_nhds (by
    linarith only [seamTolerance_pos (Real.exp (-thermalSeamLoss K g 0 w h)) h]))

theorem transverseSkeleton_miss_bound {K g ε : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    {M w h : ℕ} (hw : 0 < w)
    (he : seamTolerance (Real.exp (-seamLoss K g 0 M w h)) h ≤ ε)
    {q : ℝ} (hq : 0 < q) (m : ℕ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    q ≤ (orderedMeasuredEventMass μ (inSizeBin m))^2 →
    orderedMeasuredEventMass (iidMass μ)
      (fun t => missesTooMany ε t.1 ∨ missesTooMany ε t.2) ≤ 2*ε := by
  intro μ hbin
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  have hn := (transverseSkeleton_probability hK hg M w h).1
  have hb := (transverseSkeleton_localization hK hg M hw h hq m hbin).2.1
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  refine orderedMeasuredEventMass_mono (iidMass μ) (fun t => mul_nonneg (hn _) (hn _)) ?_
  rintro t (⟨P,hP,h⟩|⟨P,hP,h⟩)
  · exact .inl ⟨P,hP,he.trans h⟩
  · exact .inr ⟨P,hP,he.trans h⟩

end TFIMCKG
