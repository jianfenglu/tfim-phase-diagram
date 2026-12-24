module

public import TFIMCKG.NewResults.Slab.Graph
public import TFIMCKG.DisorderedBGDomain

/-!
# Extending an open half-slab to a cycle

Keep all incoming spatial layers and all internal time bonds. The
remaining layers of the full square may have arbitrary nonnegative
spatial couplings. This includes the spatial contacts across the edge
of a clipped interior, without identifying any of its exterior spins.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M n : ℕ} {S : Finset (Site L)} {b : Boundary}

/-- Physical rates before division by the period length in lattice steps. -/
def slabCycleCoupling (g : ℝ) (u : Fin (M+1) → ℝ) : FKTrotterEdge L M b → ℝ
  | .inl (_,t) => u t / ((M+1 : ℕ) : ℝ)
  | .inr _ => trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ))

def slabCyclePair (b : Boundary) (g : ℝ) (u : Fin (M+1) → ℝ)
    (x y : FKTrotterVertex L M) : ℝ :=
  disorderedIsingZeroTwoPoint (fkTrotterSrc (b := b)) fkTrotterDst
    (slabCycleCoupling g u) x y

theorem slabCycleCoupling_const (K g : ℝ) :
    slabCycleCoupling (L := L) (M := M) (b := b) g (fun _ => K) =
      fkTrotterCoupling K g := by
  funext e
  cases e <;> rfl

theorem slabCycleCoupling_nonneg {g : ℝ} {u : Fin (M+1) → ℝ}
    (hg : 0 < g) (hu : ∀ t, 0 ≤ u t) (e : FKTrotterEdge L M b) :
    0 ≤ slabCycleCoupling g u e := by
  rcases e with ⟨i,t⟩ | a
  · exact div_nonneg (hu t) (by positivity)
  · exact fkTrotterCoupling_nonneg (b := b) (show (0:ℝ) ≤ 0 from le_rfl) hg (.inr a)

def slabCycleTime (hn : n ≤ M) : Fin (n+1) ↪ Fin (M+1) :=
  Fin.castLEEmb (Nat.succ_le_succ hn)

def slabIncoming (hn : n ≤ M) : Fin n ↪ Fin (M+1) :=
  ⟨fun t => slabCycleTime hn t.succ, fun _ _ h =>
    Fin.succ_injective _ ((slabCycleTime hn).injective h)⟩

def slabCore (hn : n ≤ M) : Finset (Fin (M+1)) :=
  Finset.univ.map (slabIncoming hn)

@[simp] theorem card_slabCore (hn : n ≤ M) : (slabCore hn).card = n := by
  simp only [slabCore, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def slabCycleSite (hn : n ≤ M) : FKTrotterVertex L n ↪ FKTrotterVertex L M :=
  (Function.Embedding.refl _).prodMap (slabCycleTime hn)

def slabBondEmbedding : ↥(disorderedTouchedBonds b S) ↪ ↥(bonds L b) :=
  ⟨fun e => ⟨e.val,(Finset.mem_filter.mp e.property).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun e : ↥(bonds L b) => e.val) h)⟩

def slabCycleEdge (hn : n ≤ M) : SlabEdge b S n ↪ FKTrotterEdge L M b :=
  (slabBondEmbedding.prodMap (slabIncoming hn)).sumMap
    ((Function.Embedding.subtype (· ∈ S)).prodMap (Fin.castLEEmb (by omega)))

theorem slabCycle_incidence (hn : n ≤ M) (e : SlabEdge b S n) :
    slabCycleSite hn (slabSrc e) = fkTrotterSrc (slabCycleEdge hn e) ∧
    slabCycleSite hn (slabDst e) = fkTrotterDst (slabCycleEdge hn e) := by
  rcases e with ⟨i,t⟩ | ⟨i,t⟩
  · exact ⟨rfl,rfl⟩
  · refine ⟨rfl,Prod.ext rfl (Fin.ext ?_)⟩
    change t.val + 1 = (Fin.castLE (show n ≤ M+1 by omega) t + 1).val
    exact (Fin.val_add_one_of_lt' (i := Fin.castLE (show n ≤ M+1 by omega) t)
      (show t.val + 1 < M+1 by omega)).symm

/-- All physical edges in the open slab occur with their original
coupling on the enlarged circle. -/
theorem slabTwoPoint_le_cycle (hn : n ≤ M) {g K : ℝ} {u : Fin (M+1) → ℝ}
    (hg : 0 < g) (hu : ∀ t, 0 ≤ u t) (hk : ∀ t ∈ slabCore hn, u t = K)
    (b : Boundary) (S : Finset (Site L)) (x y : FKTrotterVertex L n) :
    slabTwoPoint b S n K g ((↑(M+1 : ℕ) : ℝ)⁻¹) x y ≤
      slabCyclePair b g u (slabCycleSite hn x) (slabCycleSite hn y) := by
  unfold slabTwoPoint slabCyclePair
  rw [disorderedZeroTwoPoint_eq_FK, disorderedZeroTwoPoint_eq_FK]
  refine fieldCut_FK_embedding (slabCycleSite hn) (slabCycleEdge hn)
    slabSrc slabDst fkTrotterSrc fkTrotterDst (slabCoupling K g _)
    (slabCycleCoupling g u) (slabCycleCoupling_nonneg hg hu) ?_
    (fun e => Or.inl (slabCycle_incidence hn e)) x y
  rintro (⟨e,t⟩|⟨i,t⟩)
  · change _ * K = u (slabIncoming hn t) / _
    rw [hk _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩), div_eq_inv_mul]
  · change trotterTemporalIsing (_ * g) = trotterTemporalIsing (g / _)
    rw [div_eq_inv_mul]

end TFIMCKG
