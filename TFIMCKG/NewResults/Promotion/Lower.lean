module

public import TFIMCKG.NewResults.Costs.Hubs
public import TFIMCKG.NewResults.Promotion.Average
public import TFIMCKG.NewResults.Promotion.Shift
public import TFIMCKG.NewResults.Contacts.Good

/-!
# From good contacts to the physical transverse cover

Appendix J.3.5, L5042–5044. First integrate success on the good data
at a fixed shift. The entire expectation is shift invariant, so the
bound survives averaging without any independence requirement between
the contact choices and the two skeletons.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology Finset
open scoped Classical

theorem mul_orderedMeasuredEventMass_le_sum {X : Type} [Fintype X]
    {μ F : X → ℝ} {A : X → Prop} {q : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hF : ∀ x, 0 ≤ F x) (hq : ∀ x, A x → q ≤ F x) :
    q * orderedMeasuredEventMass μ A ≤ ∑ x, μ x * F x := by
  rw [orderedMeasuredEventMass,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  next h => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hq x h) (hμ x)
  rw [mul_zero]
  exact mul_nonneg (hμ x) (hF x)

theorem fairFlagSuccess_nonneg {V R : Type} [Fintype V] [Fintype R]
    (visit : V → R → Prop) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ fairFlagSuccess visit p :=
  div_nonneg (sum_nonneg fun _ _ => flagMass_nonneg hp _) (by positivity)

theorem eventually_goodShiftMass_le_cover {a b C K g : ℝ} (B : ℝ)
    (ha : 0 < a) (hC : 0 < C) (hK : 0 ≤ K) (hg : 0 < g) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ {w h M m : ℕ} [NeZero w] [NeZero h]
      (ε : ℝ) (f : PairRodRule w h M), a*k ≤ (m:ℝ) →
        Real.exp (-b*k) * goodShiftMass K g m k B (C*k/Real.log k) ε f ≤
          Real.exp (-coverLoss K g M w h) := by
  filter_upwards [eventually_fairFlagSuccess B ha hC hg hb] with k hk w h M m _ _ ε f hm
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  let μ := transverseSkeleton K g M w h
  have hp : Real.exp (-4*g) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hn := (transverseSkeleton_probability hK hg M w h).1
  rw [goodShiftMass,← mul_div_assoc,div_le_iff₀ (by positivity),mul_sum]
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun z _ => ?_
  refine le_trans ?_ (unshifted_skeleton_le_cover hK hg M w (NeZero.pos h))
  rw [← sum_iidMass_fairFlagSuccess_listedAt w h M K g _ z]
  exact mul_orderedMeasuredEventMass_le_sum (μ := iidMass μ)
    (fun t => mul_nonneg (hn t.1) (hn t.2)) (fun _ => fairFlagSuccess_nonneg _ hp)
    (fun _ hgood => hk hgood.2.2.2 hm)

/-- Along any putative bad sequence the cover probability has arbitrarily
small exponential cost, first on the mesh and then in the thermal limit. -/
theorem critical_cover_lower_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {b : ℝ} (hb : 0 < b) :
    let K := tfimThermalCriticalCoupling g
    ∀ᶠ k : ℕ in atTop, ∀ H : ℕ → ℕ, Tendsto H atTop atTop →
      Tendsto (fun i => 1 - Real.exp (-thermalSeamLoss K g 0 (H i*k) (H i))) atTop (𝓝 0) →
      ∀ᶠ i in atTop,
        (∀ᶠ M : ℕ in atTop, Real.exp (-b*k) ≤ Real.exp (-coverLoss K g M (H i*k) (H i))) ∧
        Real.exp (-b*k) ≤ Real.exp (-thermalCoverLoss K g (H i*k) (H i)) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨a,B,C,c,ha,_,hC,hc,hgood⟩ := critical_goodShiftMass_of_inputs hBG g hg
  have hhalf := half_pos hb
  filter_upwards [hgood,eventually_exp_neg_le_contact_mass hc hhalf,
    eventually_goodShiftMass_le_cover B ha hC hK hg hhalf,eventually_gt_atTop 0]
    with k ht hr hs hk H hH hd
  obtain ⟨ε,_,_,he⟩ := ht H hH hd
  filter_upwards [he] with i hi
  have hh : 5 ≤ H i := hi.1
  let _ : NeZero (H i) := ⟨by omega⟩
  let _ : NeZero (H i*k) := ⟨by positivity⟩
  suffices hm : ∀ᶠ M : ℕ in atTop,
      Real.exp (-b*k) ≤ Real.exp (-coverLoss K g M (H i*k) (H i)) from
    ⟨hm,ge_of_tendsto (coverLoss_tendsto K g hg (H i*k) (H i)).neg.rexp hm⟩
  filter_upwards [hi.2] with M hM
  obtain ⟨m,hm,_,hf⟩ := hM
  obtain ⟨f,hf'⟩ := exists_pairRodRule (w := H i*k) (h := H i) (M := M)
  rw [show -b*k = -(b/2)*k + -(b/2)*k by ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (hr.trans (hf f hf')) (Real.exp_pos _).le).trans
    (hs (ε i) f hm)

end TFIMCKG
