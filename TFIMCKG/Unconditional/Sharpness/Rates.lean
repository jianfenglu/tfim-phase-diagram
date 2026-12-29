module

public import TFIMCKG.Unconditional.Sharpness.Budget
public import TFIMCKG.Unconditional.Sharpness.Score

/-!
Along an increasing path of parameters the time bonds have zero derivative.
The cost of the other bonds is paid for by the two exact FK response terms.
-/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (M : ℕ)

def velocity (v w : ℝ) : GhostTrotterEdge V E V M → ℝ
  | .inl (.inl _) => v / ((M:ℝ)+1)
  | .inl (.inr _) => 0
  | .inr _ => w / ((M:ℝ)+1)

variable {k h : ℝ → ℝ} {t g v w : ℝ}

omit [Fintype V] [Fintype E] in
theorem ghost_strength_deriv (g : ℝ) (hk : HasDerivAt k v t) (hh : HasDerivAt h w t)
    (i : GhostTrotterEdge V E V M) :
    HasDerivAt (fun a => ghostTrotterStrength M (fun _ => k a) g (fun _ => h a) i)
      (velocity M v w i) t := by
  rcases i with ((⟨e,r⟩|⟨x,r⟩)|⟨x,r⟩)
  · simpa only [ghostTrotterStrength,graphFKCoupling,Nat.cast_add,Nat.cast_one,velocity] using
      hk.div_const ((M:ℝ)+1)
  · exact hasDerivAt_const _ _
  · exact hh.div_const _

def meshRate (v k : ℝ) : ℝ := rate (v / ((M:ℝ)+1)) (k / ((M:ℝ)+1))

theorem ghost_deriv (u : V) (hg : 0 < g) (hk : HasDerivAt k v t) (hh : HasDerivAt h w t)
    (hkt : 0 < k t) (hht : 0 < h t) :
    let C := ghostInfluence s d M hkt hg hht u
    HasDerivAt (fun a => ghostTrotterMean M s d id (fun _ => k a) (fun _ => h a) g u 0)
      (meshRate M v (k t) * (∑ z, C (.inl (.inl z))) +
        meshRate M w (h t) * ∑ z, C (.inr z)) t := by
  intro C
  let S := ghostTrotterSrc (n := M) s id
  let D := ghostTrotterDst (n := M) (H := V) d
  let J (a : ℝ) := ghostTrotterStrength (V := V) (E := E) (H := V) M
    (fun _ => k a) g (fun _ => h a)
  have ha := average_deriv S D J (velocity M v w) t (ghost_strict M hkt hg hht)
    (ghost_strength_deriv M g hk hh) (reach S D (.inr ()) (.inl (u,0)))
  change HasDerivAt _ (∑ i, rate (velocity M v w i) (J t i) * C i) t at ha
  let L := fun a => ghostTrotterMean M s d id (fun _ => k a) (fun _ => h a) g u 0
  change HasDerivAt L (∑ i, rate (velocity M v w i) (J t i) * C i) t at ha
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at ha
  have hz (z : GraphFKVertex V M) :
      rate (velocity M (V := V) (E := E) v w (.inl (.inr z))) (J t (.inl (.inr z))) = 0 := by
    simp [velocity,rate]
  have ha' (z : E × Fin (M+1)) :
      rate (velocity M (V := V) v w (.inl (.inl z))) (J t (.inl (.inl z))) =
        meshRate M v (k t) := by
    simp only [velocity,J,ghostTrotterStrength,graphFKCoupling,meshRate,Nat.cast_add,Nat.cast_one]
  have hb' (z : V × Fin (M+1)) :
      rate (velocity M (E := E) v w (.inr z)) (J t (.inr z)) = meshRate M w (h t) := rfl
  simp only [hz,ha',hb',zero_mul,sum_const_zero,add_zero,← mul_sum] at ha
  exact ha

theorem meshRate_bound {p : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    v / p ≤ meshRate M v p := by
  let n : ℝ := (M:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hq := div_pos hp hn
  have hx : 0 < 1 - Real.exp (-2 * (p/n)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc
    v / p = 2*(v/n) / (2*(p/n)) := by field_simp
    _ ≤ _ := div_le_div₀ (by positivity) le_rfl hx
      (by linarith [Real.add_one_le_exp (-2*(p/n))])

theorem pay_rates {p q B P L F S : ℝ}
    (ht : 1/2 ≤ t) (hp : 0 < p) (hq : 0 < q) (hk : p ≤ P)
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hs : 0 ≤ S) (hf : 0 ≤ F)
    (hv : v = 2*(L*P)*B) (hw : q = w*t) (hpw : 0 ≤ w) :
    B*L*S + (1 + B*L)*F ≤
      (1+B*L)*t*(meshRate M v p * S + meshRate M w q * F) := by
  have htp : 0 < t := by linarith
  have hP := hp.le.trans hk
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hk' : B*L ≤ t * meshRate M v p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (meshRate_bound M hp hv0) htp.le)
    rw [← mul_div_assoc, le_div_iff₀ hp, hv]
    calc
      _ ≤ B*L*P := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (1/2)*(2*(L*P)*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  have hh' : 1 ≤ t * meshRate M w q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (meshRate_bound M hq hpw) htp.le)
    rw [← mul_div_assoc,le_div_iff₀ hq,one_mul,hw,mul_comm]
  rw [mul_add,← mul_assoc _ _ S,← mul_assoc _ _ F, mul_assoc (1+B*L) t,
    mul_assoc (1+B*L) t]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hs) (mul_le_mul_of_nonneg_right ?_ hf)
  · exact hk'.trans (le_mul_of_one_le_left ((mul_nonneg hb hl).trans hk') (le_add_of_nonneg_right (mul_nonneg hb hl)))
  · exact le_mul_of_one_le_right (by positivity) hh'

theorem costFactor_pos (P : ℝ) (hg : 0 < g) : 0 < costFactor P g := by
  unfold costFactor
  positivity

/-- Differential inequality for the parameter path, with uniform mesh cost. -/
theorem path_deriv (u : V) (hg : 0 < g) (hk : HasDerivAt k v t) (hh : HasDerivAt h w t)
    {P B : ℝ} (hkt : 0 < k t) (hht : 0 < h t) (ht : 1/2 ≤ t)
    (hp : k t ≤ P) (hq : h t ≤ 1) (hb : 0 ≤ B)
    (hv : v = 2*(costFactor P g * P)*B) (hw : h t = w*t) (hpw : 0 ≤ w)
    (hdeg : ∀ x, (univ.filter (fun e => s e = x ∨ d e = x)).card ≤ 4)
    (hB : ∀ (z : V) (a : Fin (M+1)),
      ghostTrotterMean M s d id (fun _ => k t) (fun _ => h t) g z a ≤ B) :
    let m := fun a => ghostTrotterMean M s d id (fun _ => k a) (fun _ => h a) g u 0
    ∃ m', HasDerivAt m m' t ∧
      m t * (1 - m t) ≤ (1 + B * costFactor P g) * t * m' := by
  intro m
  have hn := ghostInfluence_nonneg s d M hkt hg hht u
  refine ⟨_,ghost_deriv s d M u hg hk hh hkt hht,?_⟩
  exact (ghost_budget s d M hkt hg hht u hp hq hb hdeg hB).trans
    (pay_rates M ht hkt hht hp hb (costFactor_pos P hg).le
      (sum_nonneg fun _ _ => hn _) (sum_nonneg fun _ _ => hn _) hv hw hpw)

end TFIMCKG.Sharpness
