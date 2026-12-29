module

public import TFIMCKG.Unconditional.Sharpness.Rates
public import TFIMCKG.SpinCutGeometry
public import TFIMCKG.FieldCutMagnetization
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Compare a uniform field and half that field, simultaneously decreasing
the spatial coupling. The error must be quadratic in the uniform bound
on the magnetization. This allows iteration all the way to zero field.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
open Finset

private theorem slope_lower {m v t B L : ℝ} (hm : 0 ≤ m) (hb : m ≤ B)
    (hl : 0 ≤ L) (ht : 1/2 ≤ t) (hv : m * (1-m) ≤ (1 + B*L)*t*v) :
    -(4*(L+1)*B^2) ≤ (v*t-m)/t^2 := by
  have ht' : 0 < t := by linarith
  have hb' := hm.trans hb
  have he : m^2 + B*L*m ≤ (L+1)*B^2 := by
    nlinarith only [pow_le_pow_left₀ hm hb 2,mul_le_mul_of_nonneg_left hb
      (mul_nonneg hb' hl)]
  have ha : -(L+1)*B^2 ≤ v*t-m := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+B*L by positivity)
    linarith only [hv,he,show 0 ≤ B*L*(L+1)*B^2 by positivity]
  rw [le_div_iff₀ (by positivity : 0 < t^2)]
  have hx : 1 ≤ 4 * t^2 := by nlinarith
  linarith only [ha,mul_le_mul_of_nonneg_left hx (show 0 ≤ (L+1)*B^2 by positivity)]

theorem halve (m : ℝ → ℝ) {L B : ℝ} (hl : 0 ≤ L)
    (hd : ∀ t ∈ Set.Icc (1/2 : ℝ) 1,
      0 ≤ m t ∧ m t ≤ B ∧ ∃ v, HasDerivAt m v t ∧ m t * (1-m t) ≤ (1+B*L)*t*v) :
    m (1/2) ≤ m 1 / 2 + (L+1)*B^2 := by
  let F := fun t => m t / t
  have hf (t) (ht : t ∈ Set.Icc (1/2 : ℝ) 1) :
      HasDerivAt F (deriv F t) t ∧ -(4*(L+1)*B^2) ≤ deriv F t := by
    obtain ⟨hm,hb,v,hv,h⟩ := hd t ht
    have he : HasDerivAt F ((v*t-m t)/t^2) t := by
      simpa only [id_eq,mul_one] using
        hv.fun_div (hasDerivAt_id t) (show id t ≠ 0 from ne_of_gt
          (lt_of_lt_of_le (by norm_num) ht.1))
    rw [he.deriv]
    exact ⟨he,slope_lower hm hb hl ht.1 h⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (deriv F) (by norm_num : (1/2:ℝ)<1)
    (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Set.Ioo_subset_Icc_self ht)).1)
  have h := (hf t (Set.Ioo_subset_Icc_self ht)).2.trans_eq he
  dsimp only [F] at h
  norm_num at h
  linarith

theorem spin_degree (L : ℕ) (x : Site L) :
    (univ.filter (fun e : SpinSpatialBond L .free =>
      spinSpatialSrc e = x ∨ spinSpatialDst e = x)).card ≤ 4 := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ ?_) (card_tfim_bonds_at_site_le_four .free x)
  · intro e he
    refine mem_filter.mpr ⟨e.property,?_⟩
    have h : e.val = {spinSpatialSrc e,spinSpatialDst e} := fkSpatialEdgePair_unordered e
    rw [h]
    rcases (mem_filter.mp he).2 with rfl|rfl <;> simp
  · exact Subtype.val_injective.injOn

/-- Uniform one-step estimate on the free square, for every time mesh. -/
theorem finite_step (g P : ℝ) (hg : 0 < g) (hP : 0 < P)
    (L M : ℕ) (k h B : ℝ) (hkP : k ≤ P) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hB : 0 < B) (hshift : 0 < k - (costFactor P g * P) * B)
    (hbound : ∀ (z : Site L) (t : Fin (M+1)),
      ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free))
        spinSpatialDst id (fun _ => k) (fun _ => h) g z t ≤ B)
    (z : Site L) :
    ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free)) spinSpatialDst id
        (fun _ => k - (costFactor P g * P) * B) (fun _ => h/2) g z 0 ≤
      ghostTrotterMean M (spinSpatialSrc (L:=L) (b:=.free)) spinSpatialDst id
        (fun _ => k) (fun _ => h) g z 0 / 2 + (costFactor P g + 1) * B^2 := by
  let s := spinSpatialSrc (L:=L) (b:=.free)
  let d := spinSpatialDst (L:=L) (b:=.free)
  let v := 2 * (costFactor P g * P) * B
  let K (t : ℝ) := k + v * (t-1)
  let H (t : ℝ) := h*t
  let m (t : ℝ) := ghostTrotterMean M s d id (fun _ => K t) (fun _ => H t) g z 0
  have hpos := costFactor_pos P hg
  have hv : 0 < v := by unfold v; positivity
  have hk₀ : K (1/2) = k - (costFactor P g * P) * B := by unfold K v; ring
  have hh₀ : H (1/2) = h/2 := by unfold H; ring
  have hk₁ : K 1 = k := by simp [K]
  have hh' : H 1 = h := by simp [H]
  suffices m (1/2) ≤ m 1 / 2 + (costFactor P g + 1) * B^2 by
    simpa only [m,hk₀,hh₀,hk₁,hh'] using this
  apply halve m hpos.le
  intro t ht
  have hkt : 0 < K t := by
    rw [← hk₀] at hshift
    apply hshift.trans_le
    unfold K
    gcongr
    exact ht.1
  have hht : 0 < H t := mul_pos hh (lt_of_lt_of_le (by norm_num) ht.1)
  have hkp : K t ≤ k := add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr ht.2))
  have hhp : H t ≤ h := mul_le_of_le_one_right hh.le ht.2
  have hb (x : Site L) (a : Fin (M+1)) :
      ghostTrotterMean M s d id (fun _ => K t) (fun _ => H t) g x a ≤ B :=
    (ghostTrotterMean_parameter_order M s d id (fun _ => K t) (fun _ => k)
      (fun _ => H t) (fun _ => h) hg le_rfl (fun _ => hkt.le) (fun _ => hkp)
      (fun _ => hht.le) (fun _ => hhp) x a).trans (hbound x a)
  have hdk : HasDerivAt K v t := by
    simpa only [one_mul,mul_one] using
      ((((hasDerivAt_id' t).sub_const 1).const_mul v).const_add k)
  have hdh : HasDerivAt H h t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul h
  exact ⟨ghostTrotterMean_nonneg M s d id _ _ g hg (fun _ => hkt.le)
    (fun _ => hht.le) z 0,hb z 0,path_deriv s d M z hg hdk hdh hkt hht ht.1
      (hkp.trans hkP) (hhp.trans hh₁) hB.le rfl rfl hh.le (by
        intro x
        convert! spin_degree L x using 1
        congr 1
        ext e
        simp only [mem_filter,s,d]) hb⟩

end TFIMCKG.Sharpness
