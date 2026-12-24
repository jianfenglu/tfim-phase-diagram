module

public import TFIMCKG.NewResults.Slab.DSSPins
public import TFIMCKG.NewResults.Queries.Spatial
public import TFIMCKG.OrderedEdwardsSokal

/-!
# The finite open Ising graph for a clipped transfer

The vertex type has n+1 time layers. There is no closing edge.
At each incoming layer retain exactly the spatial bonds meeting S.
External sites occur only as specified values of individual time slices,
so a fragmented exterior profile creates no temporal compatibility
conditions. Unused isolated vertices will be pinned as well.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n : ℕ} {b : Boundary} {S : Finset (Site L)}

abbrev SlabEdge (b : Boundary) (S : Finset (Site L)) (n : ℕ) :=
  (↥(disorderedTouchedBonds b S) × Fin n) ⊕ (↥S × Fin n)

def slabPair (e : ↥(disorderedTouchedBonds b S)) : Site L × Site L :=
  fkSpatialEdgePair (b := b) ⟨e.val,(Finset.mem_filter.mp e.property).1⟩

theorem slabPair_unordered (e : ↥(disorderedTouchedBonds b S)) :
    e.val = {(slabPair e).1, (slabPair e).2} :=
  fkSpatialEdgePair_unordered (b := b) ⟨e.val,(Finset.mem_filter.mp e.property).1⟩

theorem slabPair_ne (e : ↥(disorderedTouchedBonds b S)) :
    (slabPair e).1 ≠ (slabPair e).2 := by
  have he := card_bond (Finset.mem_filter.mp e.property).1
  rw [slabPair_unordered e] at he
  intro h
  simp [h] at he

def slabSrc : SlabEdge b S n → FKTrotterVertex L n
  | .inl (e,k) => ((slabPair e).1,k.succ)
  | .inr (i,k) => (i.val,k.castSucc)

def slabDst : SlabEdge b S n → FKTrotterVertex L n
  | .inl (e,k) => ((slabPair e).2,k.succ)
  | .inr (i,k) => (i.val,k.succ)

def slabCoupling (K g h : ℝ) : SlabEdge b S n → ℝ
  | .inl _ => h*K
  | .inr _ => trotterTemporalIsing (h*g)

theorem slabCoupling_nonneg {K g h : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hh : 0 < h)
    (e : SlabEdge b S n) : 0 ≤ slabCoupling K g h e := by
  cases e with
  | inl a => exact mul_nonneg hh.le hK
  | inr a =>
    have hp : 0 < Real.tanh (h*g) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hh hg)) (Real.cosh_pos _)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le (Real.tanh_lt_one _).le)) (by norm_num)

/-- Zero-field comparator on the open graph, before applying any pins. -/
def slabTwoPoint (b : Boundary) (S : Finset (Site L)) (n : ℕ) (K g h : ℝ) :=
  disorderedIsingZeroTwoPoint (slabSrc (b := b) (S := S) (n := n))
    slabDst (slabCoupling K g h)

def slabWeight (b : Boundary) (S : Finset (Site L)) (n : ℕ) (K g h : ℝ) :=
  fkSpinWeight (slabSrc (b := b) (S := S) (n := n)) slabDst (slabCoupling K g h)

theorem slabWeight_eq (b : Boundary) (S : Finset (Site L)) (n : ℕ) (K g h : ℝ)
    (s : SpinConfig (FKTrotterVertex L n)) :
    slabWeight b S n K g h s =
      Real.exp (∑ e ∈ disorderedTouchedBonds b S, ∑ k : Fin n,
        h*K * ∏ i ∈ e, spin (s (i,k.succ))) *
      ∏ i : ↥S, ∏ k : Fin n, Real.exp (trotterTemporalIsing (h*g) *
        spin (s (i.val,k.castSucc)) * spin (s (i.val,k.succ))) := by
  rw [slabWeight, fkSpinWeight, Fintype.prod_sum_type,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) ?_ rfl
  simp_rw [← Real.exp_sum]
  rw [Finset.sum_subtype (disorderedTouchedBonds b S) (fun _ => Iff.rfl)]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slabPair_unordered e, Finset.prod_insert (by simpa using slabPair_ne e),
    Finset.prod_singleton, ← mul_assoc]
  rfl

end TFIMCKG
