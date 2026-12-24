module

public import TFIMCKG.NewResults.Skeleton.Scale
public import TFIMCKG.NewResults.Skeleton.Span

/-!
# Localization along matching meshes

Appendix J.2.3, L4901–4904. The mesh threshold is fixed at each height
before choosing the height subsequence. The bin can vary with the
chosen mesh. The same error controls both the fractional number of
missed seams and the two exceptional probabilities, up to constants
that are fixed when the aspect is fixed.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology
open scoped Classical

theorem tendsto_seamTolerance_comp {D : ℕ → ℝ} {H : ℕ → ℕ}
    (hD : Tendsto D atTop (𝓝 1)) (hH : Tendsto H atTop atTop) :
    Tendsto (fun i => seamTolerance (D i) (H i)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun i => Real.sqrt (2 * (1-D i) / D i)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hD)).div hD one_ne_zero).sqrt
  have h₂ : Tendsto (fun i => 1 / ((H i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp hH))
  simpa [seamTolerance] using h₁.add h₂

theorem critical_skeleton_localization_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ a B c : ℝ, 0 < a ∧ 0 < B ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∃ T : ℕ → ℕ, ∀ H M : ℕ → ℕ, Tendsto H atTop atTop → (∀ᶠ i in atTop, T (H i) ≤ M i) →
        Tendsto (fun i => Real.exp (-seamLoss K g 0 (M i) (H i*k) (H i))) atTop (𝓝 1) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ i, 0 < ε i) ∧ ∀ᶠ i in atTop,
          let h := H i
          let w := h*k
          letI : Fintype (Finset (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) (M i) → Bool)) :=
            inferInstance
          let μ := transverseSkeleton K g (M i) w h
          let A := fun F => ∃ P ∈ F, ε i ≤ (missedCuts horizontalCut P : ℝ) / w
          let q := c/(k:ℝ)^2
          ∃ b : ℕ, a*k/2 ≤ (b:ℝ) ∧ (b:ℝ) ≤ Real.exp (B*k) ∧
            let E := fun F => b ≤ Finset.card F ∧ Finset.card F ≤ 2*b
            q ≤ (orderedMeasuredEventMass μ E)^2 ∧
            orderedMeasuredEventMass μ A ≤ ε i ∧
            orderedMeasuredEventMass (fun t : _ × _ => μ t.1 * μ t.2)
              (fun t => A t.1 ∨ A t.2) ≤ 2 * ε i ∧
            orderedMeasuredCondMass (fun t : _ × _ => μ t.1 * μ t.2)
              (fun t => E t.1 ∧ E t.2) (fun t => A t.1 ∨ A t.2) ≤ 2 * ε i / q := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨a,B,c,ha,hB,hc,ht⟩ := critical_skeleton_bin_of_inputs hBG g hg
  refine ⟨a,B,c,ha,hB,hc,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with k ht' hk
  have he (h : ℕ) : ∃ t : ℕ, ∀ m ≥ t, 5 ≤ h →
      ∃ b : ℕ, a*k/2 ≤ (b:ℝ) ∧ (b:ℝ) ≤ Real.exp (B*k) ∧
        c/(k:ℝ)^2 ≤ (orderedMeasuredEventMass (transverseSkeleton K g m (h*k) h)
          (fun F => b ≤ F.card ∧ F.card ≤ 2*b))^2 := by
    by_cases hh : 5 ≤ h
    · obtain ⟨t,ht⟩ := eventually_atTop.1 (ht' h hh)
      exact ⟨t,fun m hm _ => ht m hm⟩
    exact ⟨0,fun _ _ h => (hh h).elim⟩
  choose T hT using he
  refine ⟨T,?_⟩
  intro H M hH hM hD
  refine ⟨_,tendsto_seamTolerance_comp hD hH,fun _ => seamTolerance_pos _ _,?_⟩
  filter_upwards [hH.eventually (eventually_ge_atTop 5),hM] with i hi hm
  obtain ⟨b,hb,hb',hμ⟩ := hT _ _ hm hi
  have hw : 0 < H i*k := Nat.mul_pos (by omega) hk
  exact ⟨b,hb,hb',hμ,transverseSkeleton_localization hK hg (M i) hw (H i)
    (by positivity : 0 < c/(k:ℝ)^2) b hμ⟩

end TFIMCKG
