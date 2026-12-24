module

public import TFIMCKG.NewResults.Winding.Weight

/-!
# Two cuts on a periodic square

Time cancels from the sum of the interaction strengths on each cut.
The endpoint separation is uniform in both time labels.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M n : ℕ}

def heightCut (L M n : ℕ) : GraphFKEdge (Site L) (CylinderEdge L L) M → Bool
  | .inl (.inr (_,j),_) => decide (j.val + 1 = n)
  | _ => false

def lowerHalf (L M : ℕ) (x : GraphFKVertex (Site L) M) := decide (x.1.2.val < L/2)

theorem heightCut_last (L M : ℕ) : heightCut L M L = transverseSwap L L M := by
  funext e
  rcases e with ⟨a|b,t⟩ | a <;> rfl

theorem heightCut_total (K g : ℝ) (M : ℕ) (hn : 1 ≤ n) (hnL : n ≤ L) :
    (∑ e, if heightCut L M n e then graphFKCoupling M (cylinderCoupling K K K) g e else 0) =
      L * K := by
  let j : Fin L := ⟨n-1, by omega⟩
  have he (i : Fin L) : i.val + 1 = n ↔ j = i := by
    simp only [j,Fin.ext_iff]
    omega
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, heightCut, graphFKCoupling,
    cylinderCoupling,axialCoupling,ite_self,he,decide_eq_true_eq,Bool.false_eq_true,
    ↓reduceIte, Finset.sum_const_zero,zero_add,add_zero,mul_ite,mul_zero,Fintype.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem heightCut_separate (hL : 3 ≤ L)
    (e : GraphFKEdge (Site L) (CylinderEdge L L) M) (he : heightCut L M L e = true) :
    heightCut L M (L/2) e = false := by
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | a <;> simp [heightCut] at he ⊢
  omega

theorem heightCut_xor (hL : 3 ≤ L) (e : GraphFKEdge (Site L) (CylinderEdge L L) M) :
    (lowerHalf L M (graphFKSrc cylinderSrc e) ^^ lowerHalf L M (graphFKDst cylinderDst e)) =
      (heightCut L M L e ^^ heightCut L M (L/2) e) := by
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | ⟨⟨i,j⟩,t⟩
  · exact Bool.xor_self _
  case inr => exact Bool.xor_self _
  change (decide (j.val < L/2) ^^ decide ((finRotate L j).val < L/2)) =
    (decide (j.val + 1 = L) ^^ decide (j.val + 1 = L/2))
  rw [finRotate_val_eq_mod]
  by_cases hj : j.val + 1 = L
  · simp [hj,show ¬j.val < L/2 by omega,show ¬L = L/2 by omega,show 0 < L/2 by omega]
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : j.val + 1 = L/2
  · simp [h,show ¬L/2 = L by omega,show j.val < L/2 by omega]
  simp [hj,h,show j.val + 1 < L/2 ↔ j.val < L/2 by omega]

private theorem heightCut_ends (e : GraphFKEdge (Site L) (CylinderEdge L L) M)
    (he : heightCut L M n e = true) (x : GraphFKVertex (Site L) M)
    (hx : x = graphFKSrc cylinderSrc e ∨ x = graphFKDst cylinderDst e) :
    x.1.2.val + 1 = n ∨ x.1.2.val = n % L := by
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | a <;> simp [heightCut] at he
  rcases hx with rfl|rfl
  · exact Or.inl he
  · exact Or.inr ((finRotate_val_eq_mod j).trans (by rw [he]))

theorem heightCut_distance (hL : 3 ≤ L)
    (e : GraphFKEdge (Site L) (CylinderEdge L L) M) (he : heightCut L M L e = true)
    (f : GraphFKEdge (Site L) (CylinderEdge L L) M) (hf : heightCut L M (L/2) f = true)
    (x : GraphFKVertex (Site L) M) (hx : x = graphFKSrc cylinderSrc e ∨ x = graphFKDst cylinderDst e)
    (y : GraphFKVertex (Site L) M) (hy : y = graphFKSrc cylinderSrc f ∨ y = graphFKDst cylinderDst f) :
    L/2-1 ≤ rodBoxDistance .periodic x.1 y.1 := by
  have hi := heightCut_ends e he x hx
  have hj := heightCut_ends f hf y hy
  rw [Nat.mod_self] at hi
  rw [Nat.mod_eq_of_lt (by omega : L/2 < L)] at hj
  apply le_max_of_le_right
  simp only [disorderedCoordinateDistance,Nat.dist]
  omega

end TFIMCKG
