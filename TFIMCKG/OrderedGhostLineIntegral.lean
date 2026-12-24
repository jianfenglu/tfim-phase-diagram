module
public import TFIMCKG.OrderedGhostContinuum

/-! The finite line-field derivative comparison transfers to the actual
continuum event law. The finite exterior/domain envelope is explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval NNReal
variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def ghostMeshLineConnection (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop)
    (t : ℝ) (e : H × Fin (M+1)) : ℝ :=
  fkGhostConditionalConnection
    (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
    (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
    (graphFKCoupling M J g) (ghostLineMeshDirections M D)
    P t (.inl (line e.1,e.2)) (.inr ())

def ghostMeshLineResponse (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ) :=
  ∑ e : H × Fin (M+1), ghostLineMeshDirections M D e *
    (ghostMeshLineConnection M s d line J D g (fun _ => True) t e -
      ghostMeshLineConnection M s d line J D g
        (fun a => ¬meshMaskedColumnCross s d mask A B a) t e)

omit [Fintype V] [Fintype E] [Fintype H] in
theorem ghostMeshMaskedColumnCross_not_allClosed {M : ℕ} (s d : E → V)
    (mask : E → Bool) (A B : V → Prop) (hAB : ∀ x, A x → ¬ B x) :
    ¬ meshMaskedColumnCross s d mask A B (fun _ : GraphFKEdge V E M => false) := by
  rintro ⟨x,y,hx,hy,h⟩
  have he : x = y := by
    clear hx hy
    induction h with
    | rel x y h =>
      obtain ⟨e,he,_⟩ := h
      rcases e with ⟨e,k⟩|⟨x,k⟩ <;> simp [maskedGraphMesh] at he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  subst y
  exact hAB x.1 hx hy

theorem ghostMeshLineNoCross_log_difference (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (u : ℝ) :
    Real.log (ghostMeshLineNoCross M s d line J D g mask A B 0) -
      Real.log (ghostMeshLineNoCross M s d line J D g mask A B u) =
      ∫ t in (0:ℝ)..u, ghostMeshLineResponse M s d line J D g mask A B t := by
  unfold ghostMeshLineNoCross ghostMeshLineResponse ghostMeshLineConnection
  exact log_fkGhostEventProbability_remove _ _ _ _ _
    (graphFKCoupling_nonneg M J g hg hJ) _ _
      (ghostMeshMaskedColumnCross_not_allClosed s d mask A B hAB) 0 u

section Continuum
variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

/-- The integrated inequality does not require uniform convergence of
derivatives or event probabilities. -/
theorem ghostContinuumLineNoCross_log_compare (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hD : ∀ x, 0 ≤ D x) (hg : 0 < g)
    (u : ℝ) (hu : 0 ≤ u)
    (hZero : 0 < ghostContinuumLineNoCross s d line J D g mask A B 0 hJ hD hg.le le_rfl)
    (hU : 0 < ghostContinuumLineNoCross s d line J D g mask A B u hJ hD hg.le hu)
    (boundary : ℕ → ℝ → ℝ) (limit : ℝ → ℝ) (C : ℝ) (bound : ℝ)
    (hbmeas : ∀ M, Measurable (boundary M))
    (hbBd : ∀ M t, t ∈ Set.Ioc 0 u → |boundary M t| ≤ bound)
    (hlim : ∀ t ∈ Set.Ioc 0 u, Tendsto (fun M => boundary M t) atTop (𝓝 (limit t)))
    (hcompare : ∀ᶠ M in atTop, ∀ t ∈ Set.Ioc 0 u,
      ghostMeshLineResponse M s d line J D g mask A B t ≤ boundary M t+C) :
    Real.log (ghostContinuumLineNoCross s d line J D g mask A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line J D g mask A B u hJ hD hg.le hu) ≤
      (∫ t in (0:ℝ)..u, limit t) + C*u := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) u)
  have hb : ∀ M, ∀ᵐ t ∂μ, ‖boundary M t‖ ≤ bound := by
    intro M
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hbBd M t ht
  have hl : ∀ᵐ t ∂μ, Tendsto (fun M => boundary M t) atTop (𝓝 (limit t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hlim t ht
  have hib (M : ℕ) : Integrable (boundary M) μ := by
    exact (integrable_const bound).mono' (hbmeas M).aestronglyMeasurable (hb M)
  have hIB (M : ℕ) : IntervalIntegrable (boundary M) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr (hib M)
  have hBDCT : Tendsto (fun M => ∫ t in (0:ℝ)..u, boundary M t) atTop
      (𝓝 (∫ t in (0:ℝ)..u, limit t)) := by
    simp only [intervalIntegral.integral_of_le hu]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => bound)
      (Eventually.of_forall fun M => (hbmeas M).aestronglyMeasurable)
      (Eventually.of_forall hb) (integrable_const _) hl
  have hZeroLim := (Real.continuousAt_log hZero.ne').tendsto.comp
    (ghostMeshLineNoCross_tendsto_continuum s d line J D g mask A B 0 hJ hD hg le_rfl)
  have hULim := (Real.continuousAt_log hU.ne').tendsto.comp
    (ghostMeshLineNoCross_tendsto_continuum s d line J D g mask A B u hJ hD hg hu)
  apply le_of_tendsto_of_tendsto (hZeroLim.sub hULim) (hBDCT.add_const (C*u))
  filter_upwards [hcompare] with M hM
  change Real.log (ghostMeshLineNoCross M s d line J D g mask A B 0) -
    Real.log (ghostMeshLineNoCross M s d line J D g mask A B u) ≤ _
  rw [ghostMeshLineNoCross_log_difference M s d line J D g mask A B hAB hJ hg]
  have hi : IntervalIntegrable (ghostMeshLineResponse M s d line J D g mask A B) volume 0 u := by
    have hP (P : (GraphFKEdge V E M → Bool) → Prop) (hp : P (fun _ => false)) (e : H × Fin (M+1)) :
        Continuous (fun t => ghostMeshLineConnection M s d line J D g P t e) := by
      unfold ghostMeshLineConnection
      simp_rw [fkGhostConditionalConnection_eq_tiltMean]
      apply Continuous.div
      · apply continuous_finsetSum
        intro z _
        exact continuous_const.mul (continuous_const.mul (continuous_id.mul continuous_const).rexp)
      · unfold fkGhostTiltPartition
        apply continuous_finsetSum
        intro z _
        exact continuous_const.mul (continuous_id.mul continuous_const).rexp
      · intro t
        exact (fkGhostTiltPartition_pos_of_allClosed _ _ _ _
          _ (graphFKCoupling_nonneg M J g hg hJ) _ P hp t).ne'
    have hcont : Continuous (ghostMeshLineResponse M s d line J D g mask A B) := by
      unfold ghostMeshLineResponse
      exact continuous_finsetSum _ fun e _ => continuous_const.mul ((hP _ trivial e).sub
        (hP _ (ghostMeshMaskedColumnCross_not_allClosed s d mask A B hAB) e))
    exact hcont.intervalIntegrable _ _
  have hbc := (hIB M).add (intervalIntegrable_const (c := C))
  have hle : (∫ t in (0:ℝ)..u, ghostMeshLineResponse M s d line J D g mask A B t) ≤
      ∫ t in (0:ℝ)..u, boundary M t + C := by
    simp only [intervalIntegral.integral_of_le hu]
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hbc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x hx
  rw [intervalIntegral.integral_add (hIB M) (intervalIntegrable_const (c := C)),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm u C] at hle
  exact hle
end Continuum
end TFIMCKG
