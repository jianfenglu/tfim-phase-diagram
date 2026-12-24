module

public import TFIMCKG.NewResults.Contacts.Data

/-!
# Good shifts for a localized pair

Appendix J.3.1, L4964–4978. At fixed aspect a width-independent
upper bound on the number of vertices allows a single tolerance
for each pair of shapes. Discarding all load failures leaves at
least one shift in two million.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {w h M k m : ℕ} [NeZero w] {K g B Δ ε : ℝ}

/-- The event to which the two thinning arguments will be applied. -/
def goodShift (m k : ℕ) (B Δ ε : ℝ) (f : PairRodRule w h M)
    (z : Bool × Fin w) (t : SkeletonPair w h M) : Prop :=
  inSizeBin m t.1 ∧ inSizeBin m t.2 ∧
  (∀ v : ListedVertex t, (missedCuts horizontalCut (listedShape t v) : ℝ) / w < ε) ∧
  listedData t f z m Δ (contactScale B k)

theorem small_remap_error {b d : ℕ} (hε : (b:ℝ) / w < ε)
    (hd : d ≤ 4*m) (hm : (m:ℝ) ≤ Real.exp (B*k))
    (hc : 4000000 * Real.exp (B*k) * (4*ε + 4/w) ≤ 2) :
    1000000 * d * (4 * b + 4) ≤ 2*w := by
  have hw : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have hd' : (d:ℝ) ≤ 4 * (m:ℝ) := by exact_mod_cast hd
  have h₁ : 1000000 * (d:ℝ) ≤ 4000000 * Real.exp (B*k) := by linarith only [hm,hd']
  have h₂ : (4 * (b:ℝ) + 4) / w ≤ 4*ε + 4/w := by
    rw [add_div,mul_div_assoc]
    gcongr
  have h₃ := (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans hc
  rw [← mul_div_assoc] at h₃
  exact_mod_cast (div_le_iff₀ hw).mp h₃

theorem many_goodShifts [NeZero h]
    {f : PairRodRule w h M} (hf : ChoosesContact f)
    {t : SkeletonPair w h M} (hp : iidMass (transverseSkeleton K g M w h) t ≠ 0)
    (hm : 0 < m) (hk : 1 < k) (hm' : (m:ℝ) ≤ Real.exp (B*k))
    (hbin : inSizeBin m t.1 ∧ inSizeBin m t.2)
    (hmiss : ¬ (missesTooMany ε t.1 ∨ missesTooMany ε t.2))
    (hc : 4000000 * Real.exp (B*k) * (4*ε + 4/w) ≤ 2)
    (hl : exceptionFraction (shiftLoadException Δ (selectPairRods f)) t ≤ 1/2000000) :
    1/2000000 ≤ exceptionFraction (goodShift m k B Δ ε f) t := by
  have hs := listed_color_sizes t hbin
  have hd := (color_card_bounds _ hs).2
  have hj := listed_seams t hmiss
  have ha := many_crossHub_shifts _ _ hm hk hm' (listed_charged t hp) hs
    (fun v => small_remap_error (hj v) hd hm' hc)
  let D := univ.filter fun z => shiftLoadException Δ (selectPairRods f) z t
  have hn : 0 < (Fintype.card (Bool × Fin w):ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 2000000 * D.card ≤ Fintype.card (Bool × Fin w) := by
    have h₀ := (div_le_div_iff₀ hn (by norm_num : (0:ℝ)<2000000)).mp hl
    rw [one_mul,mul_comm] at h₀
    exact_mod_cast h₀
  let _ : DecidableEq (Bool × Fin w) := fun _ _ => Classical.propDecidable _
  have ht := card_contact_alternatives_sdiff _ _ ha D hD
  unfold exceptionFraction
  rw [div_le_div_iff₀ (by norm_num) hn,one_mul,mul_comm]
  norm_cast
  refine ht.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro z hz
  obtain ⟨ha',hl'⟩ := mem_sdiff.mp hz
  have he : ¬ shiftLoadException Δ (selectPairRods f) z t :=
    fun h => hl' (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,hbin.1,hbin.2,hj,
    listedData_of_alternative t f z hf hp hbin he (mem_filter.mp ha').2⟩

end TFIMCKG
