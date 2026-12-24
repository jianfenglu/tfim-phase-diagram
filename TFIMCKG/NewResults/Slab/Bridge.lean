module

public import TFIMCKG.NewResults.Slab.Paint
public import TFIMCKG.NewResults.Slab.TimePath
public import TFIMCKG.NewResults.Slab.Arc

/-!
# A bridge between two columns of one replica color

For the internal bridge in Appendix L.1.2, p. 154, L5715–L5723, compare
the two columns with their temporal edges alone. Each time in a connected
monochromatic segment gives a distinct spatial contact. Adding back all
internal spatial couplings costs at most the charge of the touching bonds.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M r : ℕ} {b : Boundary} {i j : Site L} {g K : ℝ} {u : Fin (M+1) → ℝ}

/-- Lower bound for an internal bridge with at least one eighth of a period
available for the contact. -/
def slabBridgeFloor (K g : ℝ) : ℝ :=
  K / 8 * (Real.exp (-2*g)) ^ 2 / (1 + 16*K)

theorem slabBridgeFloor_pos (hK : 0 < K) (g : ℝ) : 0 < slabBridgeFloor K g := by
  unfold slabBridgeFloor
  positivity

private theorem slabBridge_contacts_sum (hM : M+1 = 8*r) (hr : 0 < r) (hK : 0 < K)
    {B : Finset (Fin (M+1))} (hcard : r ≤ B.card) (F : ↥B → ℝ)
    (hF : ∀ t, K / ((M+1 : ℕ) : ℝ) * (Real.exp (-2*g)) ^ 2 ≤ F t) :
    K / 8 * (Real.exp (-2*g)) ^ 2 ≤ ∑ t, F t := by
  refine le_trans ?_ (Finset.sum_le_sum fun t _ => hF t)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))
  rw [hM, Nat.cast_mul, Nat.cast_ofNat]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact le_of_eq (by field_simp)

private theorem slabBridge_spatial_le (i j : Site L) {J : FKTrotterEdge L M b → ℝ}
    (hJ : ∀ z, 0 ≤ J z) (c : SpinConfig (FKTrotterVertex L M))
    (p : ↥(bonds L b)) (t : Fin (M+1)) :
    replicaCoupling fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j)ᶜ J) c (.inl (p,t)) ≤
      slabCharge i j J (.inl (p,t)) := by
  rw [slabCharge, replicaCoupling_inside]
  split
  · refine (simonInsideWeight_le _ _ _ (replicaCoupling_nonneg _ _ hJ c) _).trans ?_
    rw [replicaCoupling]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hJ _)
  · rename_i hn
    have hs := ((not_slabTouch_iff i j p t).mp hn).1
    rw [simonInsideWeight, ite_eq_right (fun h => h.1 hs)]

/-- Every contact time on a connected segment of color `h` can join that
segment to the full column of the same color, in either bond orientation. -/
theorem slabBridgeFloor_le_replicaPair (e : ↥(bonds L b))
    (he : ((fkSpatialEdgePair e).1 = i ∧ (fkSpatialEdgePair e).2 = j) ∨
      ((fkSpatialEdgePair e).1 = j ∧ (fkSpatialEdgePair e).2 = i))
    (hij : i ≠ j) (hM : M+1 = 8*r) (hr : 0 < r) (hg : 0 < g) (hK : 0 < K)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (c : SpinConfig (FKTrotterVertex L M))
    (h : Bool) (B : Finset (Fin (M+1))) (hcard : r ≤ B.card)
    (hi : ∀ t ∈ B, c (i,t) = h) (hj : ∀ t, c (j,t) = h)
    (hB : ∀ R : Fin (M+1) → Fin (M+1) → Prop, Equivalence R →
      (∀ t, t ∈ B → t+1 ∈ B → R t (t+1)) → ∀ x ∈ B, ∀ y ∈ B, R x y)
    (v : Fin (M+1)) (hv : v ∈ B) (w : Fin (M+1)) :
    slabBridgeFloor K g ≤ replicaPair fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j)ᶜ
        (slabCycleCoupling (b := b) g u)) c h (i,v) (j,w) := by
  let A : Set (FKTrotterVertex L M) := (slabExterior i j)ᶜ
  let J : FKTrotterEdge L M b → ℝ := slabCycleCoupling g u
  let I := simonInsideWeight fkTrotterSrc fkTrotterDst A J
  let T : FKTrotterEdge L M b → ℝ := Sum.elim (fun _ => 0) (fun x => I (.inr x))
  let Q := replicaCoupling fkTrotterSrc fkTrotterDst T c
  let P := replicaCoupling fkTrotterSrc fkTrotterDst I c
  have hJ : ∀ z, 0 ≤ J z :=
    slabCycleCoupling_nonneg hg (fun t => (half_pos hK).le.trans (hu t).1)
  have hI : ∀ z, 0 ≤ I z := simonInsideWeight_nonneg _ _ _ hJ
  have hT : ∀ z, 0 ≤ T z := by
    rintro (p | x)
    · exact le_rfl
    · exact hI (.inr x)
  have hQ : ∀ z, 0 ≤ Q z := replicaCoupling_nonneg _ _ hT c
  have hP : ∀ z, 0 ≤ P z := replicaCoupling_nonneg _ _ hI c
  have hQ₀ (p) : Q (.inl p) = 0 := by
    simp only [Q, replicaCoupling, T, Sum.elim_inl, mul_zero, ite_self]
  have hQ₁ (x) : Q (.inr x) = P (.inr x) := rfl
  have hle : ∀ z, Q z ≤ P z := by
    rintro (p | x)
    · rw [hQ₀]
      exact hP _
    · exact (hQ₁ x).le
  have hcost : ∑ z, (P z - Q z) ≤ 16*K := by
    refine le_trans ?_ (sum_slabCharge_le i j b hK.le (fun t => (hu t).2) g)
    refine Finset.sum_le_sum fun z _ => ?_
    rcases z with ⟨p,t⟩ | x
    · rw [hQ₀, sub_zero]
      exact slabBridge_spatial_le i j hJ c p t
    · rw [hQ₁, sub_self, slabCharge]
      exact le_of_eq (ite_eq_right (fun h => h)).symm
  have hAi (t) : (i,t) ∈ A := fun ha => ha.1 rfl
  have hAj (t) : (j,t) ∈ A := by
    change ¬ (j ≠ i ∧ j ≠ j)
    rw [and_iff_right hij.symm]
    exact not_not_intro rfl
  have ht (x : Site L) (hx : ∀ t, (x,t) ∈ A) (t) :
      trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) ≤ T (.inr (x,t)) := by
    change _ ≤ simonInsideWeight fkTrotterSrc fkTrotterDst A J (.inr (x,t))
    rw [simonInsideWeight, fkTrotterSrc, fkTrotterDst, ite_eq_left ⟨hx t, hx (t+1)⟩]
    exact le_rfl
  let f : ↥B ↪ FKTrotterEdge L M b :=
    ⟨fun t => .inl (e,t.val), fun _ _ h => Subtype.ext (congrArg Prod.snd (Sum.inl.inj h))⟩
  have hf (t : ↥B) :
      ((i,t.val) = fkTrotterSrc (f t) ∧ (j,t.val) = fkTrotterDst (f t)) ∨
      ((i,t.val) = fkTrotterDst (f t) ∧ (j,t.val) = fkTrotterSrc (f t)) := by
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl ⟨Prod.ext h₁.symm rfl, Prod.ext h₂.symm rfl⟩
    · exact .inr ⟨Prod.ext h₂.symm rfl, Prod.ext h₁.symm rfl⟩
  have hcontact (t : ↥B) : K / ((M+1 : ℕ) : ℝ) ≤ P (f t) - Q (f t) := by
    have hs : c (fkTrotterSrc (f t)) = c (fkTrotterDst (f t)) ∧
        fkTrotterSrc (f t) ∈ A ∧ fkTrotterDst (f t) ∈ A := by
      rcases hf t with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [← h₁, ← h₂]
      · exact ⟨(hi t.val t.property).trans (hj t.val).symm, hAi _, hAj _⟩
      · exact ⟨(hj t.val).trans (hi t.val t.property).symm, hAj _, hAi _⟩
    rw [show Q (f t) = 0 from hQ₀ _, sub_zero]
    unfold P I
    rw [replicaCoupling, ite_eq_left hs.1, simonInsideWeight, ite_eq_left hs.2]
    change _ ≤ 2 * (u t.val / ((M+1 : ℕ) : ℝ))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [(hu t.val).1]) (Nat.cast_nonneg _)
  have hc := disorderedIsingZeroTwoPoint_contacts fkTrotterSrc fkTrotterDst hQ hle
    (i,v) (j,w) f (fun t => (i,t.val)) (fun t => (j,t.val)) hf
  rw [replicaPair, ite_eq_left ⟨hi v hv, hj w⟩, slabBridgeFloor,
    div_le_iff₀ (by positivity), mul_comm _ (1 + 16*K)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl hcost)
    (disorderedIsingZeroTwoPoint_mem_unit _ _ hP (i,v) (j,w)).1)
  refine le_trans ?_ ((le_add_of_nonneg_left
    (disorderedIsingZeroTwoPoint_mem_unit _ _ hQ (i,v) (j,w)).1).trans hc)
  refine slabBridge_contacts_sum hM hr hK hcard _ fun t => ?_
  have hl := exp_neg_two_mul_le_replicaPair_of_time_path i hg hT (ht i hAi)
    c h B hi hB v hv t.val t.property
  have hr' := exp_neg_two_mul_le_replicaPair_of_const_column j hg hT (ht j hAj)
    c h hj t.val w
  rw [replicaPair, ite_eq_left ⟨hi v hv, hi t.val t.property⟩] at hl
  rw [replicaPair, ite_eq_left ⟨hj t.val, hj w⟩] at hr'
  rw [pow_two]
  exact mul_le_mul (hcontact t)
    (mul_le_mul hl hr' (Real.exp_pos _).le ((Real.exp_pos _).le.trans hl))
    (by positivity) (sub_nonneg.mpr (hle _))

end TFIMCKG
