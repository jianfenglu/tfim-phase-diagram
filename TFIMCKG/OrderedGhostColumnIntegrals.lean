module
public import TFIMCKG.OrderedLineFieldLocalLimit

/-! Discrete-to-continuum line comparison with a different finite
physical neighborhood at each tested column. No common-neighborhood
or uniform-in-time convergence is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

theorem ghostMeshLineResponse_le_column_sum (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (ht : 0 ≤ t)
    (good : Finset H) (R : H → ℝ)
    (hgood : ∀ h ∈ good, ∀ i : Fin (M+1),
      ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t (h,i) -
      ghostMeshLineConnection M s d line J (fun _ => 1) g
        (fun a => ¬meshMaskedColumnCross s d mask A B a) t (h,i) ≤ R h) :
    ghostMeshLineResponse M s d line J (fun _ => 1) g mask A B t ≤
      (∑ h ∈ good, R h) + ((Fintype.card H - good.card : ℕ) : ℝ) := by
  let I (h : H) : ℝ := if h ∈ good then R h else 1
  have hNonneg (e : GraphFKEdge V E M ⊕ (H × Fin (M+1))) :
      0 ≤ fkAddGhostCoupling (graphFKCoupling M J g)
        (ghostLineMeshDirections M (fun _ => 1)) t e := by
    rcases e with e|⟨h,i⟩
    · exact graphFKCoupling_nonneg M J g hg hJ e
    · exact mul_nonneg ht (by unfold ghostLineMeshDirections; positivity)
  have hBd (e : H × Fin (M+1)) :
      ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t e -
        ghostMeshLineConnection M s d line J (fun _ => 1) g
          (fun a => ¬meshMaskedColumnCross s d mask A B a) t e ≤ I e.1 := by
    rcases e with ⟨h,i⟩
    by_cases hh : h ∈ good
    · simpa [I,hh] using hgood h hh i
    · have hp (P : (GraphFKEdge V E M → Bool) → Prop) :
        ghostMeshLineConnection M s d line J (fun _ => 1) g P t (h,i) ∈ Set.Icc (0:ℝ) 1 := by
        unfold ghostMeshLineConnection
        exact fkGhostConditionalConnection_mem_Icc _ _ _ _ _ _ P t hNonneg _ _
      dsimp [I]
      rw [ite_eq_right hh]
      linarith [(hp (fun _ => True)).2, (hp (fun a => ¬meshMaskedColumnCross s d mask A B a)).1]
  unfold ghostMeshLineResponse
  calc
    _ ≤ ∑ e : H × Fin (M+1), (1 / ((M:ℝ)+1))* I e.1 := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (hBd e) (by unfold ghostLineMeshDirections; positivity)
    _ = ∑ h : H, I h := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr (by ext; simp)
      intro h _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    _ = _ := by
      unfold I
      rw [Finset.sum_ite, Finset.sum_const]
      have h1 : Finset.filter (fun h => h ∈ good) Finset.univ = good := by ext; simp
      have h2 : Finset.filter (fun h => h ∉ good) Finset.univ = Finset.univ \ good := by ext; simp
      rw [h1,h2,Finset.card_sdiff]
      simp [nsmul_eq_mul]

section Continuum
variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

theorem ghostContinuumLineNoCross_log_column_integrals (s d : E → V) (line : H → V)
    (J : E → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (u : ℝ) (hu : 0 ≤ u) (good : Finset H)
    (R : ℕ → ℝ → H → ℝ) (RL : ℝ → H → ℝ)
    (hRmeas : ∀ M h, h ∈ good → Measurable (fun t => R M t h))
    (hRbd : ∀ M t, t ∈ Set.Ioc 0 u → ∀ h ∈ good, |R M t h| ≤ 1)
    (hRlim : ∀ t ∈ Set.Ioc 0 u, ∀ h ∈ good, Tendsto (fun M => R M t h) atTop (𝓝 (RL t h)))
    (hgood : ∀ M, ∀ t ∈ Set.Ioc 0 u, ∀ h ∈ good, ∀ i : Fin (M+1),
      ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t (h,i) -
      ghostMeshLineConnection M s d line J (fun _ => 1) g
        (fun a => ¬meshMaskedColumnCross s d mask A B a) t (h,i) ≤ R M t h) :
    let hD : ∀ _h : H, 0 ≤ (1:ℝ) := fun _ => zero_le_one
    Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g mask A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g mask A B u hJ hD hg.le hu) ≤
      (∑ h ∈ good, ∫ t in (0:ℝ)..u, RL t h) + ((Fintype.card H - good.card : ℕ) : ℝ)*u := by
  dsimp only
  let hD : ∀ _h : H, 0 ≤ (1:ℝ) := fun _ => zero_le_one
  have hp (t : ℝ) (ht : 0 ≤ t) := ghostContinuumLineNoCross_pos s d line J (fun _ => 1)
    g mask A B t hAB hJ hD hg ht
  have hmeas (M : ℕ) : Measurable (fun t => ∑ h ∈ good, R M t h) :=
    Finset.measurable_sum _ (hRmeas M)
  have hbd (M : ℕ) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) u) :
      |∑ h ∈ good, R M t h| ≤ (good.card : ℝ) := by
    calc
      _ ≤ ∑ h ∈ good, |R M t h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ good, (1:ℝ) := Finset.sum_le_sum fun h hh => hRbd M t ht h hh
      _ = _ := by simp
  have hlim (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) u) :
      Tendsto (fun M => ∑ h ∈ good, R M t h) atTop (𝓝 (∑ h ∈ good, RL t h)) :=
    tendsto_finsetSum _ (fun h hh => hRlim t ht h hh)
  have hh := ghostContinuumLineNoCross_log_compare s d line J (fun _ => 1) g mask A B
    hAB hJ hD hg u hu (hp 0 le_rfl) (hp u hu)
    (fun M t => ∑ h ∈ good, R M t h) (fun t => ∑ h ∈ good, RL t h)
    ((Fintype.card H - good.card : ℕ) : ℝ) (good.card : ℝ) hmeas hbd hlim
    (Eventually.of_forall (fun M t ht => ghostMeshLineResponse_le_column_sum M
      s d line J g mask A B t hJ hg ht.1.le good (R M t) (hgood M t ht)))
  rw [intervalIntegral.integral_finsetSum] at hh
  · exact hh
  · intro h hh
    let ν := volume.restrict (Set.Ioc (0:ℝ) u)
    have hm (M : ℕ) : AEStronglyMeasurable (fun t => R M t h) ν :=
      (hRmeas M h hh).aestronglyMeasurable
    have hc : ∀ᵐ t ∂ν, Tendsto (fun M => R M t h) atTop (𝓝 (RL t h)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hRlim t ht h hh
    have hmL := aestronglyMeasurable_of_tendsto_ae atTop hm hc
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
    apply (integrable_const (1:ℝ)).mono' hmL
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact
      (isClosed_Iic.preimage continuous_abs).mem_of_tendsto (hRlim t ht h hh)
        (Eventually.of_forall fun M => hRbd M t ht h hh)

end Continuum
end TFIMCKG
