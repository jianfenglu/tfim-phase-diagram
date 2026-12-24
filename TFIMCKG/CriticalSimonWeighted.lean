module
public import TFIMCKG.CriticalSimonSwitch
/-! Weighted two-colour switching, with the actual crossing-edge factor.
The inequality is valid even when some of the nonnegative edge weights vanish. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def simonLocalWeight (a : ℝ) (bit : SimonBit) : ℝ := if bit = 1 then a else 1

def simonWeight {E : Type*} [Fintype E] (w : E → ℝ) (p : E → SimonBit) : ℝ :=
  ∏ e, simonLocalWeight (w e) (p e)

theorem simonWeight_nonneg {E : Type*} [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (p : E → SimonBit) : 0 ≤ simonWeight w p := by
  apply Finset.prod_nonneg
  intro e _
  unfold simonLocalWeight
  split_ifs <;> first | exact hw e | norm_num

private theorem simon_local_swap (a : ℝ) (r b p : SimonBit) (hp : p=0 ∨ r+b=1) :
    simonLocalWeight a r * simonLocalWeight a b =
      simonLocalWeight a (r+p) * simonLocalWeight a (b+p) := by
  rcases hp with hp|hp
  · simp [hp]
  · rcases simonBit_eq_zero_or_one p with h|h
    · simp [h]
    · subst p
      rcases simonBit_eq_zero_or_one r with h₁|h₁ <;>
        rcases simonBit_eq_zero_or_one b with h₂|h₂
      · subst r b; rw [zero_add] at hp; exact (zero_ne_one hp).elim
      · subst r b; simp [simonBit_add_self,simonLocalWeight]
      · subst r b; simp [simonBit_add_self,simonLocalWeight]
      · subst r b; rw [simonBit_add_self] at hp; exact (zero_ne_one hp).elim

variable {V E : Type*} [Fintype V] [Fintype E]

theorem simonSwitch_weight (s d : E → V) (A : Set V) {x y : V} (hx : x∈A) (hy : y∉A)
    (w : E → ℝ) (p : SimonSwitchInput s d A x y) :
    simonWeight w p.val.1 * simonWeight w p.val.2 =
      w (simonSwitch s d A hx hy p).val.1 *
      simonWeight w (simonSwitch s d A hx hy p).val.2.1 *
      simonWeight w (simonSwitch s d A hx hy p).val.2.2 := by
  let q := simonInputEscape s d A hx hy p
  let e := q.edge
  have heo : ¬ (s e ∈ A ∧ d e ∈ A) := by
    intro h
    have hq := q.crossing.2
    have hout : simonOuter s d A e = d e := by simp [simonOuter,h.1]
    exact hq (hout.symm ▸ h.2)
  have hb : p.val.2 e = 0 := (p.property.2.2 e).resolve_right heo
  have hs : q.route e = 0 := (q.support e).resolve_right (fun h => heo ⟨h.1,h.2.1⟩)
  have hr : p.val.1 e = 1 := by
    have h := q.active
    change p.val.1 e + p.val.2 e = 1 at h
    simpa [hb] using h
  let r' := p.val.1 + q.route + simonDelta e
  let b' := p.val.2 + q.route
  have hr' : r' e = 0 := by
    change p.val.1 e + q.route e + simonDelta e e = 0
    simp [hr,hs,simonDelta,simonBit_add_self]
  have hb' : b' e = 0 := by
    change p.val.2 e + q.route e = 0
    simp [hb,hs]
  let Fr : E → ℝ := fun k => simonLocalWeight (w k) (p.val.1 k) *
    simonLocalWeight (w k) (p.val.2 k)
  let Fs : E → ℝ := fun k => simonLocalWeight (w k) (r' k) *
    simonLocalWeight (w k) (b' k)
  have hfr : Fr e = w e := by simp [Fr,hr,hb,simonLocalWeight]
  have hfs : Fs e = 1 := by simp [Fs,hr',hb',simonLocalWeight]
  have hp : ∏ k ∈ (Finset.univ.erase e), Fr k = ∏ k ∈ (Finset.univ.erase e), Fs k := by
    apply Finset.prod_congr rfl
    intro k hk
    have he₀ : simonDelta e k = 0 := by
      simp [simonDelta,(Finset.mem_erase.mp hk).1.symm]
    have hn : q.route k = 0 ∨ p.val.1 k + p.val.2 k = 1 :=
      (q.support k).imp id (fun p => p.2.2)
    change Fr k = simonLocalWeight (w k) ((p.val.1 k + q.route k) + simonDelta e k) *
      simonLocalWeight (w k) (p.val.2 k + q.route k)
    rw [he₀,add_zero]
    exact simon_local_swap _ _ _ _ hn
  change simonWeight w p.val.1 * simonWeight w p.val.2 =
      w e * simonWeight w r' * simonWeight w b'
  rw [mul_assoc]
  unfold simonWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  change (∏ k, Fr k) = w e * ∏ k, Fs k
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    hfr,hfs,hp,one_mul]

noncomputable instance (s d : E → V) (A : Set V) (x y : V) : Fintype (SimonSwitchInput s d A x y) :=
  by unfold SimonSwitchInput; exact Fintype.ofFinite _

noncomputable instance (s d : E → V) (A : Set V) (x y : V) : Fintype (SimonSwitchOutput s d A x y) :=
  by unfold SimonSwitchOutput; exact Fintype.ofFinite _

/-- Sum the exact weight identity using the genuine injective map. -/
theorem simonSwitch_weighted_sum_le (s d : E → V) (A : Set V) {x y : V}
    (hx : x∈A) (hy : y∉A) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ p : SimonSwitchInput s d A x y, simonWeight w p.val.1 * simonWeight w p.val.2) ≤
      ∑ q : SimonSwitchOutput s d A x y, w q.val.1 * simonWeight w q.val.2.1 * simonWeight w q.val.2.2 := by
  let G (q : SimonSwitchOutput s d A x y) :=
    w q.val.1 * simonWeight w q.val.2.1 * simonWeight w q.val.2.2
  have hG (q) : 0 ≤ G q := mul_nonneg (mul_nonneg (hw _) (simonWeight_nonneg w hw _))
    (simonWeight_nonneg w hw _)
  simp_rw [simonSwitch_weight s d A hx hy]
  change (∑ p, G (simonSwitch s d A hx hy p)) ≤ ∑ q, G q
  rw [← Finset.sum_image (f := G) (fun _ _ _ _ h => simonSwitch_injective s d A hx hy h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _ => hG q)

end TFIMCKG
