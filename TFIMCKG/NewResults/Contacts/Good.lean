module

public import TFIMCKG.NewResults.Contacts.Limits

/-!
# Good data before thinning at criticality

Appendix J.3.1, L4955–4978. On any sequence with free winding
probability tending to zero the good-data probability is bounded
below by c/k². The common size bin is chosen before the contact rule.
All constants are independent of the sequence and the mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter Topology
open scoped Classical

def GoodShiftBound (K g a B C c : ℝ) (k : ℕ) : Prop :=
  ∀ H : ℕ → ℕ, Tendsto H atTop atTop →
    Tendsto (fun i => 1 - Real.exp (-thermalSeamLoss K g 0 (H i*k) (H i))) atTop (𝓝 0) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ i, 0 < ε i) ∧ ∀ᶠ i in atTop,
      5 ≤ H i ∧ ∀ᶠ M : ℕ in atTop,
        ∃ m : ℕ, a*k ≤ (m:ℝ) ∧ (m:ℝ) ≤ Real.exp (B*k) ∧
          ∀ [NeZero (H i*k)] (f : PairRodRule (H i*k) (H i) M), ChoosesContact f →
            c / (k:ℝ)^2 ≤ goodShiftMass K g m k B (C*k/Real.log k) (ε i) f

theorem critical_goodShiftMass_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ a B C c : ℝ, 0 < a ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧
      ∀ᶠ k : ℕ in atTop, GoodShiftBound K g a B C c k := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨a,B,c,ha,hB,hc,hbin⟩ := critical_skeleton_bin_of_inputs hBG g hg
  obtain ⟨C,hC,hload⟩ := critical_shift_load_of_inputs hBG g hg 16 (by norm_num : (0:ℝ) < 2)
  refine ⟨a/2,B,C,c/4000000,by positivity,hB,hC,by positivity,?_⟩
  filter_upwards [hbin,hload,contact_load_error hc,eventually_gt_atTop 1] with k hb hl he hk
  intro H hH hD
  have hd : Tendsto (fun i => Real.exp (-thermalSeamLoss K g 0 (H i*k) (H i))) atTop (𝓝 1) := by
    simpa only [sub_zero,sub_sub_cancel] using hD.const_sub 1
  let ε i := 2 * seamTolerance (Real.exp (-thermalSeamLoss K g 0 (H i*k) (H i))) (H i)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_seamTolerance_comp hd hH).const_mul 2
  have hq : 0 < c / (k:ℝ)^2 := by positivity
  refine ⟨ε,hε,fun i => mul_pos (by norm_num) (seamTolerance_pos _ _),?_⟩
  filter_upwards [contact_height_error hk hH hε B hq,
    hH.eventually (eventually_ge_atTop 5)] with i hi hi'
  refine ⟨hi',?_⟩
  filter_upwards [hb _ hi',hl _ hi',contact_mesh_error K g hg (H i*k) (H i)]
    with M hb' hl' hM
  obtain ⟨m,hm,hm',hmass⟩ := hb'
  refine ⟨m,by rw [div_mul_eq_mul_div];exact hm,hm',?_⟩
  intro hw f hf
  let _ : NeZero (H i) := ⟨by omega⟩
  have hpos : 0 < m := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < a*k/2) hm)
  have ht := transverseSkeleton_miss_bound hK hg (NeZero.pos _) hM hq m hmass
  have hL := (hl' (selectPairRods f) (selectPairRods_card f)).2
  rw [div_right_comm c]
  exact goodShiftMass_lower hK hg hf hpos hk hm' hi.1 he.1 hmass (ht.trans hi.2) (hL.trans he.2)

/-- A polynomial cost is smaller than any fixed positive exponential rate. -/
theorem eventually_exp_neg_le_contact_mass {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-b * k) ≤ c / (k:ℝ)^2 := by
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hb)
  filter_upwards [he.eventually (ge_mem_nhds (by positivity : 0 < b^2*c)),
    eventually_gt_atTop 0] with k hk hk'
  dsimp only [Function.comp_apply] at hk
  rw [mul_pow,mul_assoc] at hk
  rw [neg_mul,le_div_iff₀' (by positivity)]
  exact le_of_mul_le_mul_left hk (by positivity)

end TFIMCKG
