module

public import TFIMCKG.NewResults.Paths.Conditional

/-! Appendix L.2.5, p. 159, L5839–5840 and L.3, p. 162, L5908–5914.
At identity seams the full flip ratio averages the conditional ratios over
exterior chains. The comparison applies even to a fragmented record that
does not occur with positive weight in that average. -/

public section

namespace TFIMCKG

open scoped Matrix ComplexOrder

variable {L m N : ℕ} (b : Boundary) {S B : Finset (Site L)} (K g h : ℝ)

/-- Positivity holds for every record, without compatibility across seams. -/
theorem meshConditionalFlip_pos (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (S : Finset (Site L)) (i : Site L) (w : Fin m → MeshRecord B N)
    (y x : SpinConfig (Site L)) :
    0 < meshConditionalFlip b K g h S i w y x := by
  rw [meshConditionalFlip, Matrix.of_apply, ← Complex.ofReal_div, Complex.zero_lt_real]
  exact div_pos (meshBridgeMass_pos b S K g h hg hh hm hN _ _ _)
    (meshBridgeMass_pos b S K g h hg hh hm hN _ _ _)

/-- The original open transfer gives positive total mass. The same normalized
exterior weights express its terminal flip ratio as a finite average. -/
theorem meshSlice_flip_ratio_average (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hB : Disjoint B S) (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    {i : Site L} (hi : i ∈ S) (y x : SpinConfig (Site L)) :
    let U := (meshSlice L b K g h ^ N)^m
    0 < U y x ∧ ∃ p : MeshChain (SpinOutside S) m N → ℝ,
      (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
        U (flip i y) x / U y x = ∑ v,
          meshConditionalFlip b K g h S i (meshExteriorRead S B v) y x * (p v : ℂ) := by
  intro U
  let W := fun v : MeshChain (SpinOutside S) m N =>
    (meshBridgeMass b S K g h v (spinRegisterSplit S y).1 (spinRegisterSplit S x).1 : ℂ) *
      meshExteriorWeight b S K g h 1 v (spinRegisterSplit S y).2 (spinRegisterSplit S x).2
  have hstep (v : MeshChain (SpinOutside S) m N) :
      0 < ∏ j : Fin m, ∏ k : Fin N,
        (meshExteriorStep b S K g h (v j k.castSucc) (v j k.succ) : ℂ) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
      Complex.zero_lt_real.mpr (meshExteriorStep_pos b S K g h hg hh _ _)
  have hw (v) : 0 ≤ W v := by
    refine mul_nonneg (Complex.zero_le_real.mpr
      (meshBridgeMass_pos b S K g h hg hh hm hN v _ _).le) ?_
    rw [meshExteriorWeight, meshSeams_one]
    exact mul_nonneg (ite_nonneg zero_le_one le_rfl) (hstep v).le
  have hsum : 0 < ∑ v, W v := by
    obtain ⟨v,hv⟩ := meshSeams_one_attained hm hN
      (spinRegisterSplit S y).2 (spinRegisterSplit S x).2
    refine Finset.sum_pos' (fun v _ => hw v) ⟨v, Finset.mem_univ _, ?_⟩
    unfold W
    rw [meshExteriorWeight, hv, one_mul]
    exact mul_pos (Complex.zero_lt_real.mpr
      (meshBridgeMass_pos b S K g h hg hh hm hN v _ _)) (hstep v)
  have hid : (1 : SpinCutMatrix (Site L)) * 1 = spinEmbedExterior S 1 := by
    rw [one_mul, map_one]
  have hden : U y x = ∑ v, W v := by
    have ht := signedMeshTest_exterior b K g h hB 1 1 1 hid
      (m := m) (N := N) (fun _ => Matrix.of fun _ _ => 1) y x
    simpa only [signedMeshTest_total, meshMark_sum, one_mul, Matrix.of_apply] using ht
  have hnum : U (flip i y) x = ∑ v,
      meshConditionalFlip b K g h S i (meshExteriorRead S B v) y x * W v := by
    have ht := signedMeshTest_flip b K g h hg hh hm hN hB hsep 1 1 1 hid hi
    simp only [one_mul] at ht
    refine (pauliX_mul_apply U i y x).symm.trans ?_
    rw [ht, signedMeshTest_exterior b K g h hB 1 1 1 hid]
    simp only [W, mul_assoc]
  have hnorm : ((∑ v, ‖W v‖ : ℝ) : ℂ) = ∑ v, W v := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun v _ => (Complex.eq_coe_norm_of_nonneg (hw v)).symm
  have hpos : 0 < ∑ v, ‖W v‖ := Complex.zero_lt_real.mp (hnorm.symm ▸ hsum)
  refine ⟨hden.symm ▸ hsum, fun v => ‖W v‖ / ∑ z, ‖W z‖,
    fun v => div_nonneg (norm_nonneg _) hpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · rw [hnum, hden, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_div, hnorm, ← Complex.eq_coe_norm_of_nonneg (hw v), mul_div_assoc]

private theorem compare_average {α ι : Type*} [Fintype ι] (r : α → ℝ) (hr : ∀ w, 0 ≤ r w)
    (f : ι → α) (p : ι → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    {a : ℝ} (ha : 1 ≤ a) (hcmp : ∀ w w', r w ≤ a * r w') (w : α) :
    let F := ∑ v, r (f v) * p v
    r w ≤ a * F ∧ |r w - F| ≤ (a - 1) * F := by
  intro F
  have h₁ : r w ≤ a * F := by
    calc
      _ = ∑ v, r w * p v := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ ∑ v, a * r (f v) * p v :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcmp w (f v)) (hp v)
      _ = a * F := by simp only [F, Finset.mul_sum, mul_assoc]
  have h₂ : F ≤ a * r w := by
    calc
      _ ≤ ∑ v, a * r w * p v :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcmp (f v) w) (hp v)
      _ = a * r w := by rw [← Finset.mul_sum, hs, mul_one]
  refine ⟨h₁, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · rw [sub_mul, one_mul]
    exact sub_le_sub h₁ le_rfl
  · rcases le_total (r w) F with hle | hle
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha))
      rw [sub_mul, one_mul]
      exact sub_le_sub h₂ le_rfl
    · exact (sub_nonpos.mpr hle).trans (mul_nonneg (sub_nonneg.mpr ha)
        (Finset.sum_nonneg fun v _ => mul_nonneg (hr _) (hp v)))

/-- Uniform profile oscillation controls every conditional flip, including
records of zero exterior weight, against the full unmarked mesh ratio. -/
theorem meshConditionalFlip_compare (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hB : Disjoint B S) (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    {i : Site L} (hi : i ∈ S) {a : ℝ} (ha : 1 ≤ a) (y x : SpinConfig (Site L))
    (hcmp : ∀ w w' : Fin m → MeshRecord B N, ‖meshConditionalFlip b K g h S i w y x‖ ≤
      a * ‖meshConditionalFlip b K g h S i w' y x‖) (w : Fin m → MeshRecord B N) :
    let U := (meshSlice L b K g h ^ N)^m
    let F := U (flip i y) x / U y x
    ‖meshConditionalFlip b K g h S i w y x‖ ≤ a * ‖F‖ ∧
      ‖meshConditionalFlip b K g h S i w y x - F‖ ≤ (a - 1) * ‖F‖ := by
  intro U F
  obtain ⟨_, p, hp, hs, havg⟩ :=
    meshSlice_flip_ratio_average b K g h hg hh hm hN hB hsep hi y x
  let r := fun u : Fin m → MeshRecord B N => ‖meshConditionalFlip b K g h S i u y x‖
  let A := ∑ v, r (meshExteriorRead S B v) * p v
  have hA : 0 ≤ A := Finset.sum_nonneg fun v _ => mul_nonneg (norm_nonneg _) (hp v)
  have hr (u : Fin m → MeshRecord B N) :
      meshConditionalFlip b K g h S i u y x = (r u : ℂ) :=
    Complex.eq_coe_norm_of_nonneg (meshConditionalFlip_pos b K g h hg hh hm hN S i u y x).le
  have hF : F = (A : ℂ) := by
    refine havg.trans ?_
    unfold A
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hr, Complex.ofReal_mul]
  rw [hF, Complex.norm_of_nonneg hA, hr w, Complex.norm_of_nonneg (show 0 ≤ r w from norm_nonneg _),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact compare_average r (fun _ => norm_nonneg _) (meshExteriorRead S B) p hp hs ha hcmp w

end TFIMCKG
