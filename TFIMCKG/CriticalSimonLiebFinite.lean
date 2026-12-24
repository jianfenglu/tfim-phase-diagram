module
public import TFIMCKG.CriticalSimonExpansion
public import TFIMCKG.CriticalTrotterSplit
/-! The literal Simon–Lieb inequality for arbitrary finite ferromagnetic
edge-indexed graphs, proved by high-temperature colour switching. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

abbrev SimonSource (s d : E → V) (p : V → SimonBit) :=
  {r : E → SimonBit // simonFlow s d r = p}

abbrev SimonInsideSource (s d : E → V) (A : Set V) (p : V → SimonBit) :=
  {r : E → SimonBit // simonFlow s d r = p ∧ simonInteriorSupport s d A r}

def simonInsideWeight (s d : E → V) (A : Set V) (w : E → ℝ) (e : E) : ℝ :=
  if s e ∈ A ∧ d e ∈ A then w e else 0

omit [Fintype V] in
private theorem simonWeight_unchanged_on_support (s d : E → V) (A : Set V)
    (w : E → ℝ) (r : E → SimonBit) (hr : simonInteriorSupport s d A r) :
    simonWeight (simonInsideWeight s d A w) r = simonWeight w r := by
  apply Finset.prod_congr rfl
  intro e _
  rcases hr e with he|he
  · simp [simonLocalWeight,he,zero_ne_one]
  · simp [simonInsideWeight,he]

omit [Fintype V] in
private theorem simonWeight_zero_off_support (s d : E → V) (A : Set V)
    (w : E → ℝ) (r : E → SimonBit) (hr : ¬simonInteriorSupport s d A r) :
    simonWeight (simonInsideWeight s d A w) r = 0 := by
  unfold simonInteriorSupport at hr
  push Not at hr
  obtain ⟨e,h₁,h₂⟩ := hr
  unfold simonWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  have he := (simonBit_eq_zero_or_one (r e)).resolve_left h₁
  have hn : ¬(s e ∈ A ∧ d e ∈ A) := fun h => h₂ h.1 h.2
  simp [simonLocalWeight,he,simonInsideWeight,hn]

private theorem simon_sum_filter_subtype {D : Type*} [Fintype D]
    (P : D → Prop) [DecidablePred P] (w : D → ℝ) :
    (∑ r : D, if P r then w r else 0) = ∑ r : {q // P q}, w r.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem simonSourceSum_as_subtype (s d : E → V) (w : E → ℝ) (p : V → SimonBit) :
    simonSourceSum s d w p = ∑ r : SimonSource s d p, simonWeight w r.val := by
  refine (show simonSourceSum s d w p =
    ∑ r : E → SimonBit, if simonFlow s d r = p then simonWeight w r else 0 from ?_).trans
    (simon_sum_filter_subtype (fun r => simonFlow s d r = p) (simonWeight w))
  unfold simonSourceSum
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : simonFlow s d r = p <;> simp [hr]

theorem simonInsideSourceSum_as_subtype (s d : E → V) (A : Set V) (w : E → ℝ)
    (p : V → SimonBit) :
    simonSourceSum s d (simonInsideWeight s d A w) p =
      ∑ r : SimonInsideSource s d A p, simonWeight w r.val := by
  refine (show _ = ∑ r : E → SimonBit,
    if simonFlow s d r = p ∧ simonInteriorSupport s d A r then simonWeight w r else 0
    from ?_).trans (simon_sum_filter_subtype
      (fun r => simonFlow s d r = p ∧ simonInteriorSupport s d A r) (simonWeight w))
  unfold simonSourceSum
  apply Finset.sum_congr rfl
  intro r _
  by_cases he : simonFlow s d r = p
  · by_cases hs : simonInteriorSupport s d A r
    · simp [he,hs,simonWeight_unchanged_on_support s d A w r hs]
    · simp [he,hs,simonWeight_zero_off_support s d A w r hs]
  · simp [he]

private def simonInputEquiv (s d : E → V) (A : Set V) (x y : V) :
    SimonSwitchInput s d A x y ≃
      SimonSource s d (simonPair x y) × SimonInsideSource s d A 0 where
  toFun r := ⟨⟨r.val.1,r.property.1⟩,⟨r.val.2,r.property.2⟩⟩
  invFun r := ⟨(r.1.val,r.2.val),r.1.property,r.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev SimonCrossingEdge (s d : E → V) (A : Set V) := {e : E // simonCrossing s d A e}

private def simonOutputEquiv (s d : E → V) (A : Set V) (x y : V) :
    SimonSwitchOutput s d A x y ≃
      Σ e : SimonCrossingEdge s d A,
        SimonSource s d (simonPair (simonOuter s d A e.val) y) ×
          SimonInsideSource s d A (simonPair x (simonInner s d A e.val)) where
  toFun r := ⟨⟨r.val.1,r.property.1⟩,⟨r.val.2.1,r.property.2.1⟩,⟨r.val.2.2,r.property.2.2⟩⟩
  invFun r := ⟨(r.1.val,r.2.1.val,r.2.2.val),r.1.property,r.2.1.property,r.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem simonLieb_sourceSum (s d : E → V) (A : Set V) {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    simonSourceSum s d w (simonPair x y) *
      simonSourceSum s d (simonInsideWeight s d A w) 0 ≤
      ∑ e : SimonCrossingEdge s d A, w e.val *
        simonSourceSum s d w (simonPair (simonOuter s d A e.val) y) *
        simonSourceSum s d (simonInsideWeight s d A w) (simonPair x (simonInner s d A e.val)) := by
  have h := simonSwitch_weighted_sum_le s d A hx hy w hw
  rw [simonSourceSum_as_subtype s d w, simonInsideSourceSum_as_subtype s d A w, Finset.sum_mul_sum]
  have hL :
      (∑ p : SimonSwitchInput s d A x y, simonWeight w p.val.1 * simonWeight w p.val.2) =
      ∑ r : SimonSource s d (simonPair x y), ∑ b : SimonInsideSource s d A 0, simonWeight w r.val * simonWeight w b.val := by
    calc
      _ = ∑ q : SimonSource s d (simonPair x y) × SimonInsideSource s d A 0,
          simonWeight w q.1.val * simonWeight w q.2.val :=
        Fintype.sum_equiv (simonInputEquiv s d A x y) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_prod_type _
  simp_rw [simonSourceSum_as_subtype s d w, simonInsideSourceSum_as_subtype s d A w]
  have hR :
      (∑ q : SimonSwitchOutput s d A x y, w q.val.1 * simonWeight w q.val.2.1 * simonWeight w q.val.2.2) =
      ∑ e : SimonCrossingEdge s d A,
        w e.val * (∑ r : SimonSource s d (simonPair (simonOuter s d A e.val) y), simonWeight w r.val) *
          ∑ b : SimonInsideSource s d A (simonPair x (simonInner s d A e.val)), simonWeight w b.val := by
    calc
      _ = ∑ q : Σ e : SimonCrossingEdge s d A,
          SimonSource s d (simonPair (simonOuter s d A e.val) y) ×
            SimonInsideSource s d A (simonPair x (simonInner s d A e.val)),
          w q.1.val * simonWeight w q.2.1.val * simonWeight w q.2.2.val :=
        Fintype.sum_equiv (simonOutputEquiv s d A x y) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro e _
        simp only [Fintype.sum_prod_type]
        rw [mul_assoc, Finset.sum_mul_sum,Finset.mul_sum]
        simp only [Finset.mul_sum,mul_assoc]
  rw [hL,hR] at h
  exact h

theorem simonSourceSum_zero_pos (s d : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    0 < simonSourceSum s d w 0 := by
  rw [simonSourceSum_as_subtype]
  let z : SimonSource s d 0 := ⟨0,simonFlow_zero s d⟩
  have h0 : simonWeight w z.val = 1 := by simp [z,simonWeight,simonLocalWeight,zero_ne_one]
  have hl := Finset.single_le_sum (f := fun r : SimonSource s d 0 => simonWeight w r.val)
      (fun r _ => simonWeight_nonneg w hw r.val) (Finset.mem_univ z)
  rw [h0] at hl
  exact zero_lt_one.trans_le hl

/-- The inner interactions are literal original interactions, zeroed on
the complement; irrelevant isolated vertices cancel under normalization. -/
theorem simonLieb_finite (s d : E → V) (A : Set V) {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    fkConnectionProb s d J x y ≤
      ∑ e : SimonCrossingEdge s d A, Real.tanh (J e.val) *
        fkConnectionProb s d (simonInsideWeight s d A J) x (simonInner s d A e.val) *
        fkConnectionProb s d J (simonOuter s d A e.val) y := by
  let w (e : E) := Real.tanh (J e)
  have hw (e) : 0 ≤ w e := by
    dsimp [w]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le
  have hz (e : E) : 0 ≤ simonInsideWeight s d A w e := by
    unfold simonInsideWeight
    split_ifs <;> first | exact hw e | exact le_rfl
  have hwEq : (fun e => Real.tanh (simonInsideWeight s d A J e)) =
      simonInsideWeight s d A w := by
    funext e
    by_cases he : s e ∈ A ∧ d e ∈ A <;> simp [simonInsideWeight,he,w]
  change (fkFreeAverage s d J (fun a => if fkIntrinsicConnected s d a x y then 1 else 0)) ≤ _
  simp_rw [fkConnectionProb,simonConnection_expansion,hwEq]
  let D₁ := simonSourceSum s d w 0
  let D₂ := simonSourceSum s d (simonInsideWeight s d A w) 0
  have hd₁ : 0 < D₁ := simonSourceSum_zero_pos s d w hw
  have hd₂ : 0 < D₂ := simonSourceSum_zero_pos s d _ hz
  have hraw := simonLieb_sourceSum s d A hx hy w hw
  have h := (div_le_div_iff_of_pos_right (mul_pos hd₁ hd₂)).mpr hraw
  convert h using 1
  · change simonSourceSum s d w (simonPair x y) / D₁ =
      (simonSourceSum s d w (simonPair x y) * D₂) / (D₁*D₂)
    field_simp
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    change w e.val * (_ / D₂) * (_ / D₁) = (w e.val * _ * _) / (D₁*D₂)
    field_simp
    ring

end TFIMCKG
