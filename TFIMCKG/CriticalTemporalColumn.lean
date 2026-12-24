module
public import TFIMCKG.CriticalShellReduction
public import TFIMCKG.FiniteFKEdgeEnergy
public import TFIMCKG.FiniteFKCorrelation

/-! Uniform no-cut probability and the exact discrete-time transfer of the
critical signal to the measured seam. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Classical BigOperators

def columnEdgeEmbedding {L M : ℕ} (b : Boundary) (y : Site L) :
    Fin (M+1) ↪ FKTrotterEdge L M b :=
  ⟨fun t => Sum.inr (y,t), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

/-- All physical temporal bonds on one periodic column, including its
closing edge. -/
def fkTemporalColumnEdges {L M : ℕ} (b : Boundary) (y : Site L) : Finset (FKTrotterEdge L M b) :=
  Finset.univ.map (columnEdgeEmbedding b y)

private theorem tanh_closed_to_open (x : ℝ) :
    (1 - Real.tanh x) / (1 + Real.tanh x) = Real.exp (-2*x) := by
  rw [Real.tanh_eq]
  have hh : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [show -2*x = -x + -x by ring, Real.exp_add]
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * Real.exp (-x)) hex]

private theorem column_probability_product {L M : ℕ} (b : Boundary) (y : Site L)
    (K g : ℝ) (hg : 0 < g) :
    (∏ e ∈ fkTemporalColumnEdges (M := M) b y,
      (1 - Real.exp (-2 * fkTrotterCoupling K g e)) /
        (1 + Real.exp (-2 * fkTrotterCoupling K g e))) = Real.exp (-2*g) := by
  unfold fkTemporalColumnEdges
  rw [Finset.prod_map]
  have he (t : Fin (M+1)) :
      Real.exp (-2 * fkTrotterCoupling K g (columnEdgeEmbedding b y t)) =
        Real.tanh (g / ((M+1 : ℕ) : ℝ)) :=
    fkTrotterTemporalClosure hg (y,t)
  simp_rw [he, tanh_closed_to_open]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Finite-mesh no-death probability with the exact mesh-uniform constant. -/
theorem fkTemporalColumn_open_ge {L M : ℕ} (b : Boundary) (y : Site L)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    Real.exp (-2*g) ≤ fkFreeAverage (fkTrotterSrc (M := M) (b := b))
      fkTrotterDst (fkTrotterCoupling K g)
      (fkAllOpenIndicator (fkTemporalColumnEdges b y)) := by
  rw [← column_probability_product (M := M) b y K g hg]
  exact fkFreeAverage_all_open_ge_indicator
    (V := FKTrotterVertex L M) (E := FKTrotterEdge L M b)
    (fkTrotterSrc (L := L) (M := M) (b := b))
    (fkTrotterDst (L := L) (M := M) (b := b))
    (fkTrotterCoupling (L := L) (M := M) (b := b) K g)
    (fkTrotterCoupling_nonneg (L := L) (M := M) (b := b) hK hg)
    (fkTemporalColumnEdges (L := L) (M := M) b y)

/-- If all the column's temporal bonds are open, every point on it is
genuinely connected to the time-zero point without boundary wiring. -/
theorem fkTemporalColumn_connected {L M : ℕ} (b : Boundary) (y : Site L)
    (a : FKTrotterEdge L M b → Bool) (t : Fin (M+1))
    (ha : ∀ e ∈ fkTemporalColumnEdges b y, a e = true) :
    fkIntrinsicConnected fkTrotterSrc fkTrotterDst a (y,t) (y,0) := by
  have hgo (k : ℕ) (hk : k < M+1) :
      fkIntrinsicConnected fkTrotterSrc fkTrotterDst a (y,0) (y,⟨k,hk⟩) := by
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hk' : k < M+1 := by omega
      let t₀ : Fin (M+1) := ⟨k,hk'⟩
      have hone : 1 < M+1 := by omega
      have ht : t₀ + 1 = (⟨k+1,hk⟩ : Fin (M+1)) := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hone]
        exact Nat.mod_eq_of_lt hk
      let e : FKTrotterEdge L M b := columnEdgeEmbedding b y t₀
      have he : e ∈ fkTemporalColumnEdges b y := by
        unfold fkTemporalColumnEdges
        exact Finset.mem_map.mpr ⟨t₀, Finset.mem_univ _, rfl⟩
      have hD : fkTrotterDst e = (y,⟨k+1,hk⟩) := by change (y,t₀+1) = _; rw [ht]
      exact Relation.EqvGen.trans _ _ _ (ih hk')
        (Relation.EqvGen.rel _ _ ⟨e, ha e he, rfl, hD⟩)
  exact Relation.EqvGen.symm _ _ (hgo t.val t.isLt)

set_option maxHeartbeats 800000 in
/-- The finite critical-signal step with the native, uniform temporal
factor. It uses the actual free Trotter probability, not an auxiliary
domination or an assumed positive-association axiom. -/
theorem fkTrotter_signal_to_sameTime {L M : ℕ} (b : Boundary)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (s : Fin (M+1))
    {a : ℝ} (ha : 0 ≤ a)
    (hxy : a ≤ fkFreeAverage (fkTrotterSrc (b := b)) fkTrotterDst
      (fkTrotterCoupling K g)
      (fun w : FKTrotterEdge L M b → Bool =>
        if fkIntrinsicConnected fkTrotterSrc fkTrotterDst w (x,0) (y,s) then 1 else 0)) :
    a * Real.exp (-2*g) ≤ fkFreeAverage (fkTrotterSrc (b := b) (M := M)) fkTrotterDst
      (fkTrotterCoupling K g)
      (fun w => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst w (x,0) (y,0) then 1 else 0) := by
  let S : Finset (FKTrotterEdge L M b) := fkTemporalColumnEdges b y
  refine critical_fk_equalTime_signal (V := FKTrotterVertex L M) (E := FKTrotterEdge L M b)
    fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g) (fun e => fkTrotterCoupling_nonneg hK hg e)
    (x,0) (y,s) (y,0) (fun w => ∀ e ∈ S, w e = true) ?_ ?_ ha (Real.exp_pos _).le hxy ?_
  · intro u v huv hu e he
    have h := huv e
    rw [hu e he] at h
    cases hv : v e
    · rw [hv] at h
      exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) h)
    · rfl
  · intro w hw
    exact fkTemporalColumn_connected b y w s hw
  · refine (@fkTemporalColumn_open_ge L M b y K g hK hg).trans_eq ?_
    congr 1
    funext w
    by_cases hw : ∀ e ∈ S, w e = true
    · have hw' : ∀ e ∈ fkTemporalColumnEdges b y, w e = true := hw
      simp only [fkAllOpenIndicator, ite_eq_left hw', ite_eq_left hw]
    · have hw' : ¬ (∀ e ∈ fkTemporalColumnEdges b y, w e = true) := hw
      simp only [fkAllOpenIndicator, ite_eq_right hw', ite_eq_right hw]

end TFIMCKG
