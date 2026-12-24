module

public import TFIMCKG.NewResults.Slab.Paint
public import TFIMCKG.NewResults.Slab.Color

/-!
# Removing the spatial interactions at two columns

For a fixed color, isolating the two columns changes the orientation
partition by a bounded factor. The change depends only on the total
incident spatial coupling, not on how often the columns change color.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem replicaMass_le_exp_mul (s d : E → V) (J P : E → ℝ) (c : SpinConfig V)
    {R : ℝ} (h : ∑ e, 2 * |J e - P e| ≤ R) :
    replicaMass s d J c ≤ Real.exp R * replicaMass s d P c := by
  rw [replicaMass, replicaMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [fkSpinWeight, fkSpinWeight, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp, ← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) h
  have hs (a : V) : |spin (z a)| = 1 := by cases z a <;> simp [spin]
  rw [← sub_mul, ← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,hs,hs,mul_one,mul_one,replicaCoupling,replicaCoupling]
  split
  · rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  · rw [sub_zero,abs_zero]
    positivity

end

variable {L M : ℕ} {b : Boundary} {i j : Site L} {K g : ℝ} {u : Fin (M+1) → ℝ}

/-- Only the temporal interactions remain on the two marked columns. -/
def slabBare (i j : Site L) (J : FKTrotterEdge L M b → ℝ) (e : FKTrotterEdge L M b) : ℝ :=
  if slabTouch i j e then 0 else J e

theorem slabBare_cost (i j : Site L) (b : Boundary) (hK : 0 ≤ K) (hg : 0 < g)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    ∑ e, 2 * |J e - slabBare i j J e| ≤ 16 * K := by
  intro J
  have hJ (e) : 0 ≤ J e := slabCycleCoupling_nonneg hg
    (fun t => (div_nonneg hK (by norm_num)).trans (hu t).1) e
  refine le_trans (Finset.sum_le_sum fun e _ => ?_)
    (sum_slabCharge_le i j b hK (fun t => (hu t).2) g)
  rw [slabBare, slabCharge]
  split
  · rw [sub_zero, abs_of_nonneg (hJ e)]
  · rw [sub_self, abs_zero, mul_zero]

/-- The same constant bounds both directions for every coloring. -/
theorem slabBare_mass_bounds (i j : Site L) (b : Boundary) (hK : 0 ≤ K) (hg : 0 < g)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (c : SpinConfig (FKTrotterVertex L M)) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    let Z := replicaMass fkTrotterSrc fkTrotterDst J c
    let Z₀ := replicaMass fkTrotterSrc fkTrotterDst (slabBare i j J) c
    Z ≤ Real.exp (16*K) * Z₀ ∧ Z₀ ≤ Real.exp (16*K) * Z := by
  intro J Z Z₀
  have h := slabBare_cost i j b hK hg hu
  refine ⟨replicaMass_le_exp_mul _ _ J _ _ h, replicaMass_le_exp_mul _ _ _ J _ ?_⟩
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) h
  rw [abs_sub_comm]

/-- The raw factors of the orientation measure. -/
def replicaFactor {V E : Type} (s d : E → V) (J : E → ℝ) (c z : SpinConfig V) (e : E) : ℝ :=
  Real.exp (replicaCoupling s d J c e * spin (z (s e)) * spin (z (d e)))

private theorem slabBare_space (i j : Site L) (J : FKTrotterEdge L M b → ℝ)
    (c z : SpinConfig (FKTrotterVertex L M)) (p q : SlabTraces M)
    (e : ↥(bonds L b)) (t : Fin (M+1)) :
    replicaFactor fkTrotterSrc fkTrotterDst (slabBare i j J)
      (slabPaint i j c p) (slabPaint i j z q) (.inl (e,t)) =
    replicaFactor fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J)
        c z (.inl (e,t)) := by
  by_cases he : slabTouch i j (.inl (e,t))
  · have hn := mt (not_slabTouch_iff i j e t).mpr (not_not.mpr he)
    simp only [replicaFactor,replicaCoupling,slabBare,simonInsideWeight,ite_eq_left he]
    rw [ite_eq_right (show ¬(fkTrotterSrc (.inl (e,t)) ∈ slabExterior i j ∧
      fkTrotterDst (.inl (e,t)) ∈ slabExterior i j) from hn)]
    simp
  · obtain ⟨h₁,h₂⟩ := (not_slabTouch_iff i j e t).mp he
    simp only [replicaFactor,replicaCoupling,slabBare,simonInsideWeight,ite_eq_right he]
    rw [ite_eq_left (show fkTrotterSrc (.inl (e,t)) ∈ slabExterior i j ∧
      fkTrotterDst (.inl (e,t)) ∈ slabExterior i j from ⟨h₁,h₂⟩)]
    simp only [fkTrotterSrc,fkTrotterDst,slabPaint_eqOn i j _ _ h₁,slabPaint_eqOn i j _ _ h₂]
    rfl

private theorem slabBare_time (hij : i ≠ j) (b : Boundary) (g : ℝ) (u : Fin (M+1) → ℝ)
    (c z : SpinConfig (FKTrotterVertex L M)) (p q : SlabTraces M) (x : Site L) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    let B := 2 * trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))
    (∏ t, replicaFactor fkTrotterSrc fkTrotterDst (slabBare i j J)
      (slabPaint i j c p) (slabPaint i j z q) (.inr (x,t))) =
    (∏ t, replicaFactor fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J)
        c z (.inr (x,t))) *
      (if x = i then slabOrientationWeight B p.1 q.1 else 1) *
      (if x = j then slabOrientationWeight B p.2 q.2 else 1) := by
  intro J B
  have hb (t : Fin (M+1)) : slabBare i j J (.inr (x,t)) = J (.inr (x,t)) :=
    ite_eq_right (fun h => h)
  by_cases hi : x = i
  · subst x
    simp only [replicaFactor,replicaCoupling,hb,simonInsideWeight,fkTrotterSrc,fkTrotterDst,
      slabExterior,Set.mem_ofPred_eq,ne_eq,not_true_eq_false,false_and,ite_false,ite_true,hij,
      slabPaint_left,mul_zero,ite_self,zero_mul,Real.exp_zero,Finset.prod_const_one,one_mul,
      mul_one,slabOrientationWeight]
    refine Finset.prod_congr rfl fun t _ => ?_
    split <;> simp [B,J,slabCycleCoupling]
  by_cases hj : x = j
  · subst x
    simp only [replicaFactor,replicaCoupling,hb,simonInsideWeight,fkTrotterSrc,fkTrotterDst,
      slabExterior,Set.mem_ofPred_eq,ne_eq,not_true_eq_false,and_false,ite_false,
      ite_true,hi,slabPaint_right hij,mul_zero,ite_self,zero_mul,Real.exp_zero,
      Finset.prod_const_one,one_mul,mul_one,slabOrientationWeight]
    refine Finset.prod_congr rfl fun t _ => ?_
    split <;> simp [B,J,slabCycleCoupling]
  simp only [replicaFactor,replicaCoupling,hb,simonInsideWeight,fkTrotterSrc,fkTrotterDst,
    slabExterior,Set.mem_ofPred_eq,ne_eq,hi,hj,not_false_eq_true,and_self,ite_true,ite_false,
    slabPaint,mul_one]

theorem slabBare_weight (hij : i ≠ j) (b : Boundary) (g : ℝ) (u : Fin (M+1) → ℝ)
    (c z : SpinConfig (FKTrotterVertex L M)) (p q : SlabTraces M) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    let B := 2 * trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))
    fkSpinWeight fkTrotterSrc fkTrotterDst (replicaCoupling fkTrotterSrc fkTrotterDst
      (slabBare i j J) (slabPaint i j c p)) (slabPaint i j z q) =
    fkSpinWeight fkTrotterSrc fkTrotterDst (replicaCoupling fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J) c) z *
      slabOrientationWeight B p.1 q.1 * slabOrientationWeight B p.2 q.2 := by
  intro J B
  change (∏ e, replicaFactor fkTrotterSrc fkTrotterDst (slabBare i j J)
    (slabPaint i j c p) (slabPaint i j z q) e) =
    (∏ e, replicaFactor fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J) c z e) * _ * _
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,slabBare_space, J,
    slabBare_time hij b g u c z p q, Finset.prod_mul_distrib,Fintype.prod_ite_eq',
    mul_assoc,B]

/-- Multiplication by the number of pairs of free columns compensates
for their isolated copies in the exterior partition. -/
theorem slabBare_mass (hij : i ≠ j) (b : Boundary) (g : ℝ) (u : Fin (M+1) → ℝ)
    (c : SpinConfig (FKTrotterVertex L M)) (p : SlabTraces M) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    let θ := trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))
    Fintype.card (SlabTraces M) *
      replicaMass fkTrotterSrc fkTrotterDst (slabBare i j J) (slabPaint i j c p) =
    replicaMass fkTrotterSrc fkTrotterDst
        (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J) c *
      replicaMass id (fun t => t+1) (fun _ => θ) p.1 *
      replicaMass id (fun t => t+1) (fun _ => θ) p.2 := by
  intro J θ
  rw [replicaMass, ← sum_slabPaint hij, replicaMass_cycle, replicaMass_cycle]
  simp only [J, θ, slabBare_weight hij b g u, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rfl

end TFIMCKG
