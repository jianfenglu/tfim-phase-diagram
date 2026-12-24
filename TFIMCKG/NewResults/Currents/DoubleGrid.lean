module

public import TFIMCKG.NewResults.Currents.Tori
public import TFIMCKG.NewResults.Currents.Contact

/-!
# The two diagonal covers of the square

Appendix I.3.2, p. 111, L4614–L4617. The first cover is the tilted
square. The second gives the ordinary square with twice the side length.
Each identification preserves all mesh times and edge couplings.
-/

@[expose] public noncomputable section

namespace TFIMCKG.SpatialGrid

section Reindex

variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  {s d : E → V} {s' d' : F → W} {J : E → ℝ} {I : F → ℝ} {p : E → Bool}
  (u : V × Bool ≃ W) (v : E × Bool ≃ F)
  (hs : ∀ e b, s' (v (e, b)) = u (s e, b))
  (hd : ∀ e b, d' (v (e, b)) = u (d e, b ^^ p e))
  (hJ : ∀ e b, I (v (e, b)) = J e)

include hs hd hJ

private theorem sheetPairWeight_cover (z : SpinConfig W) :
    sheetPairWeight s d J p 0 0 (fun i => z (u (i, false))) (fun i => z (u (i, true))) =
      disorderedIsingWeight s' d' I 0 z := by
  simp only [sheetPairWeight, Pi.zero_apply, add_zero, sub_zero, zero_mul,
    Finset.sum_const_zero, disorderedIsingWeight, Real.exp_zero, mul_one, fkSpinWeight,
    ← Real.exp_sum]
  apply congrArg Real.exp
  rw [← Equiv.sum_comp v, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, hJ, hs, hd, mul_add, ← mul_assoc]
  rw [add_comm]
  cases p e <;> rfl

/-- A spin configuration on the cover restricts to one configuration on
each sheet. Reindexing the bond sum gives the ordinary zero-field weight. -/
private theorem log_sheetPartition_cover [DecidableEq V] [DecidableEq W] :
    Real.log (sheetPartition s d J p 0 0) = fieldLogZ s' d' I 0 := by
  let split : SpinConfig W ≃ SpinConfig V × SpinConfig V :=
    (((u.symm.trans (Equiv.prodComm V Bool)).arrowCongr (Equiv.refl Bool)).trans
      (Equiv.curry Bool V Bool)).trans (Equiv.boolArrowEquivProd _)
  rw [sheetPartition, fieldLogZ, ← Fintype.sum_prod_type']
  apply congrArg Real.log
  symm
  exact Fintype.sum_equiv split _ _ fun z => (sheetPairWeight_cover u v hs hd hJ z).symm

end Reindex

section Grid

variable {R T : Type}

/-- Change the spatial labels of a two-sheet mesh, keeping its time coordinate. -/
private def coverTime (M : ℕ) (u : R × Bool ≃ T) :
    GraphFKVertex R M × Bool ≃ GraphFKVertex T M :=
  (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans <|
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr u (Equiv.refl _))

/-- Realize the unsigned cover as a single grid by intertwining both forward steps. -/
theorem log_sheetPartition_eq_fieldLogZ [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (K g : ℝ) (M : ℕ) (G : SpatialGrid R) (H : SpatialGrid T) (p : R ⊕ R → Bool)
    (u : R × Bool ≃ T)
    (hx : ∀ r b, H.X (u (r, b)) = u (G.X r, b ^^ p (.inl r)))
    (hy : ∀ r b, H.Y (u (r, b)) = u (G.Y r, b ^^ p (.inr r))) :
    Real.log (sheetPartition (graphFKSrc src) (graphFKDst G.dst)
      (graphFKCoupling M (fun _ => K) g) (spatialSeam p) 0 0) =
    fieldLogZ (graphFKSrc src) (graphFKDst H.dst)
      (graphFKCoupling M (fun _ => K) g) 0 := by
  let a : (R ⊕ R) × Bool ≃ T ⊕ T :=
    (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr u u)
  let v : GraphFKEdge R (R ⊕ R) M × Bool ≃ GraphFKEdge T (T ⊕ T) M :=
    (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (coverTime M a) (coverTime M u))
  refine log_sheetPartition_cover (coverTime M u) v ?_ ?_ ?_
  · rintro (⟨r | r, t⟩ | ⟨r, t⟩) b <;> rfl
  · rintro (⟨r | r, t⟩ | ⟨r, t⟩) b
    · exact congrArg (fun w => (w, t)) (hx r b)
    · exact congrArg (fun w => (w, t)) (hy r b)
    · exact congrArg (fun c => (u (r, c), t + 1)) (Bool.xor_false b).symm
  · rintro (⟨r | r, t⟩ | ⟨r, t⟩) b <;> rfl

end Grid

/-- Crossing either coordinate seam exchanges sheets on the ordinary square. -/
theorem square_diagonal (K g : ℝ) (M L : ℕ) [NeZero L] :
    Real.log (sheetPartition (graphFKSrc src) (graphFKDst (square L).dst)
      (graphFKCoupling M (fun _ => K) g) (spatialSeam (fun e => squareP e ^^ squareQ e)) 0 0) =
    fieldLogZ (graphFKSrc src) (graphFKDst (diamond L).dst)
      (graphFKCoupling M (fun _ => K) g) 0 := by
  refine log_sheetPartition_eq_fieldLogZ K g M (square L) (diamond L) _ (Equiv.refl _) ?_ ?_
  · rintro ⟨i, j⟩ b
    simp only [Equiv.refl_apply, diamond_X, square_X, squareP, squareQ, Bool.xor_false]
  · rintro ⟨i, j⟩ b
    simp only [Equiv.refl_apply, diamond_Y, square_Y, squareP, squareQ, Bool.false_xor]

variable {L : ℕ}

/-- Concatenate two copies of an axis, with the first copy labeled false. -/
private def doubleAxis (L : ℕ) : Fin L × Bool ≃ Fin (L + L) :=
  ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans finSumFinEquiv

private theorem doubleAxis_val (i : Fin L) (b : Bool) :
    (doubleAxis L (i, b)).val = if b then L + i.val else i.val := by
  cases b <;> rfl

private theorem rotate_doubleAxis (i : Fin L) (b : Bool) :
    finRotate (L + L) (doubleAxis L (i, b)) =
      doubleAxis L (finRotate L i, b ^^ wrap i) := by
  apply Fin.ext
  rw [finRotate_val_eq_mod, doubleAxis_val, doubleAxis_val, finRotate_val_eq_mod]
  by_cases hi : i.val + 1 = L
  · rw [show wrap i = true from decide_eq_true hi]
    cases b
    · change (i.val + 1) % (L + L) = L + (i.val + 1) % L
      rw [hi, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · change (L + i.val + 1) % (L + L) = (i.val + 1) % L
      rw [Nat.add_assoc, hi, Nat.mod_self, Nat.mod_self]
  · rw [show wrap i = false from decide_eq_false hi, Bool.xor_false]
    have h : i.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt h]
    cases b
    · exact Nat.mod_eq_of_lt (show i.val + 1 < L + L by omega)
    · change (L + i.val + 1) % (L + L) = L + (i.val + 1)
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

/-- With the two successive sheet bits `b,t`, the half-axis labels in
the doubled square are `b ^^ t` and `t`. -/
private def diamondEquiv (L : ℕ) :
    (CylinderVertex L L × Bool) × Bool ≃ CylinderVertex (L + L) (L + L) :=
  let bits := (Equiv.prodComm Bool Bool).trans <|
    (sheetStep (Equiv.refl Bool) id).trans (Equiv.prodComm _ _)
  (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) bits).trans <|
      (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (doubleAxis L) (doubleAxis L))

private theorem diamondEquiv_apply (i j : Fin L) (b t : Bool) :
    diamondEquiv L (((i, j), b), t) =
      (doubleAxis L (i, b ^^ t), doubleAxis L (j, t)) := rfl

/-- The diagonal cover of the tilted square has ordinary periods of length `L + L`. -/
theorem diamond_diagonal (K g : ℝ) (M L : ℕ) [NeZero L] :
    Real.log (sheetPartition (graphFKSrc src) (graphFKDst (diamond L).dst)
      (graphFKCoupling M (fun _ => K) g) (spatialSeam (fun e => diamondP e ^^ diamondQ e)) 0 0) =
    fieldLogZ (graphFKSrc src) (graphFKDst (square (L + L)).dst)
      (graphFKCoupling M (fun _ => K) g) 0 := by
  refine log_sheetPartition_eq_fieldLogZ K g M (diamond L) (square (L + L)) _
    (diamondEquiv L) ?_ ?_
  · rintro ⟨⟨i, j⟩, b⟩ t
    simp only [diamond_X, diamondP, diamondQ, Bool.xor_self, Bool.xor_false,
      diamondEquiv_apply, square_X, rotate_doubleAxis, Bool.xor_right_comm b t (wrap i)]
  · rintro ⟨⟨i, j⟩, b⟩ t
    simp only [diamond_Y, diamondP, diamondQ, diamondEquiv_apply, square_Y, rotate_doubleAxis]
    cases wrap j <;> cases b <;> cases t <;> rfl

end TFIMCKG.SpatialGrid
