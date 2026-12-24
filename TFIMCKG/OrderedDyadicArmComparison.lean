module
public import TFIMCKG.OrderedDyadicFailureSum
public import TFIMCKG.OrderedAnnulusNestedDrop

/-! Section 3.6, equation (8), on one actual physical graph. The
hypotheses are bounds for the local failure in each collar under
the common ambient law, not an unwired substitution for that law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

variable {V E : Type*}

theorem orderedFKRadialTwoArmFailure_of_ambient
    (s d : E → V) (r : V → ℕ) (a : E → Bool) {j j' : ℕ} (hfit : j≤j') :
    orderedFKRadialTwoArmFailure s d r a j →
      orderedFKRadialTwoArmFailure s d r
        (orderedAnnulusRegionMask s d (fun u => r u≤j') a) j := by
  rintro ⟨x,u,hx,hu,hxA,huA,hn⟩
  have he := orderedAnnulusRegionMask_nested s d (fun v => r v≤j) (fun v => r v≤j')
    (fun _ h => h.trans hfit) a
  have hSame (y : V) : orderedFKRadialArm s d r
      (orderedAnnulusRegionMask s d (fun u => r u≤j') a) y j ↔ orderedFKRadialArm s d r a y j := by
    unfold orderedFKRadialArm
    rw [he]
  exact ⟨x,u,hx,hu,(hSame _).mpr hxA,(hSame _).mpr huA,
    fun hh => hn (fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le s d _ a) hh)⟩

theorem orderedFKRadialArm_measure_compare
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s d : E → V) (r : V → ℕ)
    (hNear : ∀ e, r (s e)≤r (d e)+1 ∧ r (d e)≤r (s e)+1)
    (a : Ω → E → Bool) (x : V) (hx : r x=0) (collar : ℕ → ℕ)
    (r₀ T p : ℕ) (hr : 0<r₀) (hT : r₀≤T) (hp : 1≤p)
    (U C c : ℝ) (hU : 0≤U) (hC : 0≤C) (hc : 0<c)
    (hFit : ∀ j, r₀≤j → j<T → j≤collar j)
    (hUnique : ∀ j, r₀≤j → j<T → μ.real {w | orderedFKRadialTwoArmFailure s d r
      (orderedAnnulusRegionMask s d (fun v => r v≤collar j) (a w)) j}≤U/(j:ℝ)^p)
    (hFace : ∀ j, r₀≤j → j<T →
      μ.real {w | ¬orderedFKRadialLongFace s d r (a w) j}≤C*Real.exp (-c*(j:ℝ))) :
    μ.real ({w | orderedFKRadialArm s d r (a w) x r₀} \
            {w | orderedFKRadialArm s d r (a w) x T})≤
      2*(U+C*(p.factorial:ℝ)/c^p)/(r₀:ℝ)^p := by
  let A (j : ℕ) := {w | orderedFKRadialArm s d r (a w) x j}
  let F (j : ℕ) := {w | orderedFKRadialTwoArmFailure s d r
      (orderedAnnulusRegionMask s d (fun v => r v≤collar j) (a w)) j} ∪
    {w | ¬orderedFKRadialLongFace s d r (a w) j}
  let D := U+C*(p.factorial:ℝ)/c^p
  have hD : 0≤D := by unfold D; positivity
  have hExists : ∃ i : ℕ, T≤2^i*r₀ := by
    refine ⟨T,T.lt_two_pow_self.le.trans ?_⟩
    simpa only [mul_one] using (Nat.mul_le_mul_left (2^T) (by omega : 1≤r₀))
  let J := Nat.find hExists
  have hJ : T≤2^J*r₀ := Nat.find_spec hExists
  have hJlt (i : ℕ) (hi : i<J) : 2^i*r₀<T :=
    lt_of_not_ge (Nat.find_min hExists hi)
  have hLo (i : ℕ) : r₀≤2^i*r₀ := by
    have hPow : 1≤(2:ℕ)^i := Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) i)
    simpa only [one_mul] using (Nat.mul_le_mul_right r₀ hPow)
  apply ordered_dyadic_failure_to_target μ A F p hp D hD J r₀ T hr hJ
  · intro w hw
    exact orderedFKRadialArm_antitone_at s d r hNear (a w) (by omega) hJ hw
  · intro i hi w hw
    let j := 2^i*r₀
    have hj : 0<j := by unfold j; positivity
    have hD' : 2^(i+1)*r₀=2*j := by unfold j; rw [pow_succ']; ring
    by_cases hO : orderedFKRadialTwoArmFailure s d r
      (orderedAnnulusRegionMask s d (fun v => r v≤collar j) (a w)) j
    · exact Or.inl hO
    · by_cases hF : orderedFKRadialLongFace s d r (a w) j
      · have ha : orderedFKRadialArm s d r (a w) x (2*j) :=
          orderedFKRadialArm_double_of_twoArm_and_face s d r hNear (a w) hj
            (by omega) hw.1
            (fun hn => hO (orderedFKRadialTwoArmFailure_of_ambient s d r (a w)
              (hFit j (hLo i) (hJlt i hi)) hn)) hF
        have ha' : w∈A (2*j) := ha
        exact False.elim (hw.2 (by simpa only [hD'] using ha'))
      · exact Or.inr hF
  · intro i hi
    let j := 2^i*r₀
    have hj : 0<(j:ℝ) := by unfold j; positivity
    have hFac : 0<(p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hNum : Real.exp (-c*(j:ℝ)) ≤ (p.factorial:ℝ)/(c^p*(j:ℝ)^p) := by
      have h := Real.pow_div_factorial_le_exp (c*(j:ℝ)) (by positivity) p
      have hh := (div_le_iff₀ hFac).mp h
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← mul_pow,neg_mul,Real.exp_neg,inv_mul_eq_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hh)
    calc
      _ ≤ U/(j:ℝ)^p + C*Real.exp (-c*(j:ℝ)) := (measureReal_union_le _ _).trans
        (add_le_add (hUnique j (hLo i) (hJlt i hi)) (hFace j (hLo i) (hJlt i hi)))
      _ ≤ _ := (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hNum hC)).trans_eq (by
        unfold D
        rw [← div_div,← mul_div_assoc,← add_div]
        congr 1 <;> ring)

end TFIMCKG
