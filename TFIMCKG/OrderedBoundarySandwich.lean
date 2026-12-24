module

public import TFIMCKG.FiniteFKAssociation

/-! Finite FK conditional boundary comparison, including arbitrary events
of the exterior, not only increasing events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section FiniteComparison
variable {A B : Type*} [Fintype A] [Fintype B]

def finiteSlicePartition (w : A × B → ℝ) (b : B) : ℝ := ∑ a : A, w (a,b)

def finiteSliceMean (w f : A × B → ℝ) (b : B) : ℝ :=
  (∑ a : A, w (a,b) * f (a,b)) / finiteSlicePartition w b

omit [Fintype B] in
/-- Holley's comparison of conditional slices. This version handles
zero weights as long as both conditioning slices have positive mass. -/
theorem finiteSliceMean_mono_of_logSupermod [DistribLattice A] [Lattice B]
    (w f : A × B → ℝ) (hw : ∀ z, 0 ≤ w z) (hf : ∀ z, 0 ≤ f z) (hm : Monotone f)
    (hs : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) {b b' : B} (hle : b ≤ b')
    (hpos : 0 < finiteSlicePartition w b) (hpos' : 0 < finiteSlicePartition w b') :
    finiteSliceMean w f b ≤ finiteSliceMean w f b' := by
  have hmain := four_functions_theorem_univ
    (f₁ := fun a : A => w (a,b) * f (a,b)) (f₂ := fun a : A => w (a,b'))
    (f₃ := fun a : A => w (a,b)) (f₄ := fun a : A => w (a,b') * f (a,b'))
    (fun a => mul_nonneg (hw _) (hf _)) (fun a => hw _) (fun a => hw _)
    (fun a => mul_nonneg (hw _) (hf _)) (fun a a' => by
      have h := hs (a,b) (a',b')
      change w (a,b)*w (a',b') ≤ w (a⊓a',b⊓b') * w (a⊔a',b⊔b') at h
      rw [inf_eq_left.mpr hle,sup_eq_right.mpr hle] at h
      have hf' : f (a,b) ≤ f (a⊔a',b') := hm ⟨le_sup_left,hle⟩
      calc
        _ = (w (a,b)*w (a',b')) * f (a,b) := by ring
        _ ≤ (w (a⊓a',b) * w (a⊔a',b')) * f (a⊔a',b') :=
          mul_le_mul h hf' (hf _) (mul_nonneg (hw _) (hw _))
        _ = _ := by ring)
  unfold finiteSliceMean
  exact (div_le_div_iff₀ hpos hpos').2 (by simpa [finiteSlicePartition,mul_comm] using hmain)

def finiteExteriorMean (w f : A × B → ℝ) (P : B → Prop) : ℝ :=
  (∑ b : B, if P b then ∑ a : A, w (a,b) * f (a,b) else 0) /
    (∑ b : B, if P b then finiteSlicePartition w b else 0)

/-- An arbitrary exterior event preserves the interval of conditional
means, without any event monotonicity. Zero-weight slices contribute zero. -/
theorem finiteExteriorMean_mem_Icc (w f : A × B → ℝ) (hw : ∀ z, 0 ≤ w z)
    (P : B → Prop) (u v : ℝ) (hp : 0 < ∑ b : B, if P b then finiteSlicePartition w b else 0)
    (hb : ∀ b, P b → 0 < finiteSlicePartition w b → finiteSliceMean w f b ∈ Set.Icc u v) :
    finiteExteriorMean w f P ∈ Set.Icc u v := by
  unfold finiteExteriorMean
  constructor
  · apply (le_div_iff₀ hp).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    by_cases hP : P b
    · simp only [hP, ite_true]
      by_cases hbpos : 0 < finiteSlicePartition w b
      · exact (le_div_iff₀ hbpos).mp (hb b hP hbpos).1
      · have hz : ∀ a : A, w (a,b) = 0 := by
          have he : finiteSlicePartition w b = 0 := le_antisymm (le_of_not_gt hbpos)
            (Finset.sum_nonneg fun a _ => hw (a,b))
          intro a
          exact congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun a => hw (a,b))).mp he) a
        simp [finiteSlicePartition,hz]
    · simp [hP]
  · apply (div_le_iff₀ hp).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    by_cases hP : P b
    · simp only [hP, ite_true]
      by_cases hbpos : 0 < finiteSlicePartition w b
      · simpa [mul_comm] using (div_le_iff₀ hbpos).mp (hb b hP hbpos).2
      · have hz : ∀ a : A, w (a,b) = 0 := by
          have he : finiteSlicePartition w b = 0 := le_antisymm (le_of_not_gt hbpos)
            (Finset.sum_nonneg fun a _ => hw (a,b))
          intro a
          exact congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun a => hw (a,b))).mp he) a
        simp [finiteSlicePartition,hz]
    · simp [hP]

end FiniteComparison

section FKComparison
variable {V E G : Type*} [Fintype V] [Fintype E] [Fintype G]
variable (src dst : E ⊕ G → V) (J : E ⊕ G → ℝ)

def fkBoundarySliceWeight (a : (E → Bool) × (G → Bool)) : ℝ :=
  fkFreeBondMarginal src dst J (Sum.elim a.1 a.2)

theorem fkBoundarySliceWeight_logSupermodular (hJ : ∀ e, 0 ≤ J e) (x y : (E → Bool) × (G → Bool)) :
    fkBoundarySliceWeight src dst J x * fkBoundarySliceWeight src dst J y ≤
      fkBoundarySliceWeight src dst J (x ⊓ y) * fkBoundarySliceWeight src dst J (x ⊔ y) := by
  have h := fkFreeBondMarginal_logsupermodular src dst J hJ (Sum.elim x.1 x.2) (Sum.elim y.1 y.2)
  have he : Sum.elim x.1 x.2 ⊓ Sum.elim y.1 y.2 = Sum.elim (x ⊓ y).1 (x ⊓ y).2 := by
    funext z; cases z <;> rfl
  have hu : Sum.elim x.1 x.2 ⊔ Sum.elim y.1 y.2 = Sum.elim (x ⊔ y).1 (x ⊔ y).2 := by
    funext z; cases z <;> rfl
  rw [he,hu] at h
  exact h

/-- For the exact normalized finite FK law, conditional connection means
increase with the frozen exterior configuration. No monotonicity is
required of events used subsequently to condition the exterior. -/
theorem fkBoundary_connection_mono (hJ : ∀ e, 0 ≤ J e) (x y : V) {b b' : G → Bool} (h : b ≤ b')
    (hpos : 0 < finiteSlicePartition (fkBoundarySliceWeight src dst J) b)
    (hpos' : 0 < finiteSlicePartition (fkBoundarySliceWeight src dst J) b') :
    let F := fun a : (E → Bool) × (G → Bool) =>
      if fkIntrinsicConnected src dst (Sum.elim a.1 a.2) x y then (1:ℝ) else 0
    finiteSliceMean (fkBoundarySliceWeight src dst J) F b ≤
      finiteSliceMean (fkBoundarySliceWeight src dst J) F b' := by
  dsimp only
  apply finiteSliceMean_mono_of_logSupermod _ _
    (fun a => fkFreeBondMarginal_nonneg src dst J hJ _) (fun a => by split_ifs <;> norm_num)
    ?_ (fkBoundarySliceWeight_logSupermodular src dst J hJ) h hpos hpos'
  intro a a' ha
  have hh : Sum.elim a.1 a.2 ≤ (Sum.elim a'.1 a'.2 : E ⊕ G → Bool) := by
    rintro (e|e)
    · exact ha.1 e
    · exact ha.2 e
  by_cases hc : fkIntrinsicConnected src dst (Sum.elim a.1 a.2) x y
  · simp [hc,fkIntrinsicConnected_mono hh hc]
  · simp [hc]; split_ifs <;> norm_num

/-- Maximal supported exterior: bonds of zero physical coupling stay
closed. This is necessary when the graph represents a lateral cut. -/
def fkMaxExterior : G → Bool := fun e => decide (0 < J (.inr e))

private theorem fkBoundarySlice_pos_of_supported (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : b ≤ fkMaxExterior J) :
    0 < finiteSlicePartition (fkBoundarySliceWeight src dst J) b := by
  let q : E → Bool := fun _ => false
  have hp : 0 < fkBoundarySliceWeight src dst J (q,b) := by
    unfold fkBoundarySliceWeight fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters]
    refine mul_pos (by positivity) ?_
    unfold fkBondWeight
    apply Finset.prod_pos
    rintro (e|e) _
    · exact Real.exp_pos _
    · change 0 < (if b e then 1-Real.exp (-2*J (.inr e)) else Real.exp (-2*J (.inr e)))
      by_cases he : b e = true
      · rw [ite_eq_left he, sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
        have hp := hb e
        rw [he] at hp
        have hw : (fkMaxExterior J) e = true := by
          cases hh : fkMaxExterior J e
          · rw [hh] at hp
            exact False.elim ((by decide : ¬ (true ≤ false)) hp)
          · rfl
        have hi : 0 < J (.inr e) := by simpa [fkMaxExterior] using hw
        linarith
      · exact by simpa [he] using Real.exp_pos (-2*J (.inr e))
  unfold finiteSlicePartition
  exact hp.trans_le (Finset.single_le_sum (f := fun a => fkBoundarySliceWeight src dst J (a,b))
    (fun _ _ => fkFreeBondMarginal_nonneg src dst J hJ _) (Finset.mem_univ q))

private theorem fkBoundarySlice_supported_of_pos (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hp : 0 < finiteSlicePartition (fkBoundarySliceWeight src dst J) b) : b ≤ fkMaxExterior J := by
  intro e
  by_contra he
  have h₁ : b e = true := by cases h : b e <;> simp [h] at he ⊢
  have h₂ : ¬ 0 < J (.inr e) := by
    rwa [h₁, show (true ≤ fkMaxExterior J e) = (fkMaxExterior J e = true) by
      cases fkMaxExterior J e <;> simp, fkMaxExterior, decide_eq_true_eq] at he
  have heq : J (.inr e) = 0 := le_antisymm (le_of_not_gt h₂) (hJ _)
  have hz (a : E → Bool) : fkBoundarySliceWeight src dst J (a,b) = 0 := by
    unfold fkBoundarySliceWeight fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters]
    have hb : fkBondWeight J (Sum.elim a b) = 0 := by
      unfold fkBondWeight
      apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr e))
      simp [h₁,heq]
    rw [hb,mul_zero]
  unfold finiteSlicePartition at hp
  simp [hz] at hp

/-- For a finite FK graph, conditioning on any positive-probability
event observable from exterior edges traps connectivity between the
all-closed and all-supported-open exterior values. The event itself need
not be increasing. -/
theorem fkBoundaryExteriorConnection_mem_Icc (hJ : ∀ e, 0 ≤ J e) (x y : V) (P : (G → Bool) → Prop)
    (hP : 0 < ∑ b : G → Bool, if P b then finiteSlicePartition (fkBoundarySliceWeight src dst J) b else 0) :
    let w := fkBoundarySliceWeight src dst J
    let F := fun a : (E → Bool) × (G → Bool) =>
      if fkIntrinsicConnected src dst (Sum.elim a.1 a.2) x y then (1:ℝ) else 0
    finiteExteriorMean w F P ∈ Set.Icc
      (finiteSliceMean w F (fun _ => false)) (finiteSliceMean w F (fkMaxExterior J)) := by
  apply finiteExteriorMean_mem_Icc _ _ (fun _ => fkFreeBondMarginal_nonneg src dst J hJ _) P _ _ hP
  intro b _ hb
  have hbot {a : G → Bool} : (fun _ => false) ≤ a := by intro i; simp
  have hp₁ := fkBoundarySlice_pos_of_supported src dst J hJ (fun _ => false) hbot
  have hp₂ := fkBoundarySlice_pos_of_supported src dst J hJ (fkMaxExterior J) le_rfl
  exact ⟨fkBoundary_connection_mono src dst J hJ x y hbot hp₁ hb,
    fkBoundary_connection_mono src dst J hJ x y (fkBoundarySlice_supported_of_pos src dst J hJ b hb) hb hp₂⟩

/-- Same exterior conditional mean without any factorization convention
in the event, i.e. written directly as two sums over bond configurations. -/
theorem fkBoundaryExteriorConnection_eq_bondSums (x y : V) (P : (G → Bool) → Prop) :
    let F := fun a : (E → Bool) × (G → Bool) =>
      if fkIntrinsicConnected src dst (Sum.elim a.1 a.2) x y then (1:ℝ) else 0
    finiteExteriorMean (fkBoundarySliceWeight src dst J) F P =
      (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inr) ∧ fkIntrinsicConnected src dst a x y
        then fkFreeBondMarginal src dst J a else 0) /
      (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inr) then fkFreeBondMarginal src dst J a else 0) := by
  let φ : ((G → Bool) × (E → Bool)) ≃ (E ⊕ G → Bool) := {
    toFun p := Sum.elim p.2 p.1
    invFun a := (a ∘ Sum.inr,a ∘ Sum.inl)
    left_inv _ := rfl
    right_inv a := by funext z; cases z <;> rfl }
  unfold finiteExteriorMean finiteSlicePartition
  dsimp only
  have hflat (H : (G → Bool) → (E → Bool) → ℝ) :
      (∑ b : G → Bool, if P b then ∑ a : E → Bool, H b a else 0) =
        ∑ p : (G → Bool) × (E → Bool), if P p.1 then H p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : P b <;> simp [hb]
  rw [hflat,hflat]
  congr 1
  · apply Fintype.sum_equiv φ
    rintro ⟨b,a⟩
    change (if P b then fkFreeBondMarginal src dst J (Sum.elim a b) *
      (if fkIntrinsicConnected src dst (Sum.elim a b) x y then 1 else 0) else 0) = _
    have hb : (Sum.elim a b) ∘ Sum.inr = b := rfl
    change _ = (if P ((Sum.elim a b) ∘ Sum.inr) ∧ fkIntrinsicConnected src dst (Sum.elim a b) x y
      then fkFreeBondMarginal src dst J (Sum.elim a b) else 0)
    rw [hb]
    by_cases hp : P b <;> by_cases hc : fkIntrinsicConnected src dst (Sum.elim a b) x y <;> simp [hp,hc]
  · apply Fintype.sum_equiv φ
    rintro ⟨b,a⟩
    rfl

end FKComparison
end TFIMCKG
