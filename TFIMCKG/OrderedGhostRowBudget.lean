module
public import TFIMCKG.OrderedGhostPositive
public import TFIMCKG.OrderedGhostLeaf

/-! The explicit row budget in the line-field comparison. Time
averaging cancels the number of mesh slices exactly, and exceptional
end columns cost at most one each. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators Topology

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

/-- An actual normalized finite ghost-connection mass is in [0,1],
including the convention for a vanishing conditional denominator. -/
theorem fkGhostConditionalConnection_mem_Icc (s d : E → V) (sx dx : H → V)
    (J : E → ℝ) (B : H → ℝ) (P : (E → Bool) → Prop) (t : ℝ)
    (hJ : ∀ e, 0 ≤ fkAddGhostCoupling J B t e) (x y : V) :
    fkGhostConditionalConnection s d sx dx J B P t x y ∈ Set.Icc (0:ℝ) 1 := by
  let W := fkFreeBondMarginal (Sum.elim s sx) (Sum.elim d dx) (fkAddGhostCoupling J B t)
  let A := ∑ a : E ⊕ H → Bool, if P (a ∘ Sum.inl) ∧
    fkIntrinsicConnected (Sum.elim s sx) (Sum.elim d dx) a x y then W a else 0
  let Z := ∑ a : E ⊕ H → Bool, if P (a ∘ Sum.inl) then W a else 0
  have hW (a : E ⊕ H → Bool) : 0 ≤ W a := fkFreeBondMarginal_nonneg _ _ _ hJ _
  have hA : 0 ≤ A := Finset.sum_nonneg (fun a _ => by split_ifs <;> first | exact hW a | rfl)
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun a _ => by split_ifs <;> first | exact hW a | rfl)
  have hAZ : A ≤ Z := by
    unfold A Z
    apply Finset.sum_le_sum
    intro ω _
    by_cases hP : P (ω ∘ Sum.inl)
    · by_cases hC : fkIntrinsicConnected (Sum.elim s sx) (Sum.elim d dx) ω x y
      · simp [hP,hC]
      · simpa [hP,hC] using hW ω
    · simp [hP]
  change A/Z ∈ Set.Icc (0:ℝ) 1
  refine ⟨div_nonneg hA hZ,?_⟩
  by_cases h : Z = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne hZ (Ne.symm h))).mpr hAZ

/-- For unit line strength directions, each good row position contributes
at most its wired-minus-free envelope, and every exceptional row position
costs at most one. The time mesh count cancels from this bound. -/
theorem ghostMeshLineResponse_le_good_bad_columns (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (ht : 0 ≤ t)
    (bad : Finset H) (r : ℝ)
    (hgood : ∀ h ∉ bad, ∀ i : Fin (M+1),
      ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t (h,i) -
      ghostMeshLineConnection M s d line J (fun _ => 1) g
        (fun a => ¬meshMaskedColumnCross s d mask A B a) t (h,i) ≤ r) :
    ghostMeshLineResponse M s d line J (fun _ => 1) g mask A B t ≤
      ((Fintype.card H - bad.card : ℕ) : ℝ)*r + (bad.card : ℝ) := by
  let I (h : H) : ℝ := if h ∈ bad then 1 else r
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
    by_cases hh : h ∈ bad
    · have hp (P : (GraphFKEdge V E M → Bool) → Prop) :
        ghostMeshLineConnection M s d line J (fun _ => 1) g P t (h,i) ∈ Set.Icc (0:ℝ) 1 := by
        unfold ghostMeshLineConnection
        exact fkGhostConditionalConnection_mem_Icc _ _ _ _ _ _ P t hNonneg _ _
      dsimp [I]
      rw [ite_eq_left hh]
      linarith [(hp (fun _ => True)).2, (hp (fun a => ¬meshMaskedColumnCross s d mask A B a)).1]
    · simpa [I,hh] using hgood h hh i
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
      rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const]
      have h1 : Finset.filter (fun h => h ∈ bad) Finset.univ = bad := by ext; simp
      have h2 : Finset.filter (fun h => h ∉ bad) Finset.univ = Finset.univ \ bad := by ext; simp
      rw [h1,h2,Finset.card_sdiff]
      simp [nsmul_eq_mul,add_comm]

section Continuum
open scoped Interval
variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

/-- Integrated continuum domain comparison for the actual row field.
The positive endpoint requirements are proved, not hypotheses. The
good-column exterior reindexing and the finite local response limits
are the remaining precisely identified inputs. -/
theorem ghostContinuumLineNoCross_log_good_bad_columns (s d : E → V) (line : H → V)
    (J : E → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (u : ℝ) (hu : 0 ≤ u) (bad : Finset H) (R : ℕ → ℝ → ℝ) (RL : ℝ → ℝ)
    (hRmeas : ∀ M, Measurable (R M))
    (hRbd : ∀ M t, t ∈ Set.Ioc 0 u → |R M t| ≤ 1)
    (hRlim : ∀ t ∈ Set.Ioc 0 u, Tendsto (fun M => R M t) atTop (𝓝 (RL t)))
    (hgood : ∀ᶠ M in atTop, ∀ t ∈ Set.Ioc 0 u, ∀ h ∉ bad, ∀ i : Fin (M+1),
      ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t (h,i) -
      ghostMeshLineConnection M s d line J (fun _ => 1) g
        (fun a => ¬meshMaskedColumnCross s d mask A B a) t (h,i) ≤ R M t) :
    let hD : ∀ _h : H, 0 ≤ (1:ℝ) := fun _ => zero_le_one
    Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g mask A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g mask A B u hJ hD hg.le hu) ≤
      ((Fintype.card H - bad.card : ℕ) : ℝ) * (∫ t in (0:ℝ)..u, RL t) + (bad.card : ℝ)*u := by
  dsimp only
  let N : ℝ := ((Fintype.card H - bad.card : ℕ) : ℝ)
  let hD : ∀ _h : H, 0 ≤ (1:ℝ) := fun _ => zero_le_one
  have hp (t : ℝ) (ht : 0 ≤ t) := ghostContinuumLineNoCross_pos s d line J (fun _ => 1)
    g mask A B t hAB hJ hD hg ht
  have hh := ghostContinuumLineNoCross_log_compare s d line J (fun _ => 1) g mask A B
    hAB hJ hD hg u hu (hp 0 le_rfl) (hp u hu)
    (fun M t => N*R M t) (fun t => N*RL t) (bad.card : ℝ) N
    (fun M => (hRmeas M).const_mul N)
    (fun M t ht => by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ N by positivity)]
      exact mul_le_of_le_one_right (show 0 ≤ N by positivity) (hRbd M t ht))
    (fun t ht => (hRlim t ht).const_mul N)
    (by
      filter_upwards [hgood] with M hM
      intro t ht
      exact ghostMeshLineResponse_le_good_bad_columns M s d line J g mask A B t hJ hg ht.1.le
        bad (R M t) (hM t ht))
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh

end Continuum
end TFIMCKG
