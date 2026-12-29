module
public import TFIMCKG.Unconditional.Sharpness.Pin
public import TFIMCKG.FieldCutMagnetization

/-!
Transpose the isolated-column estimate to the positive-field graph with
a single permanent ghost. The cut at a site includes the bridge cells on
each incident spatial label and all its longitudinal field cells.
-/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (M : ℕ)

def around (x : V) : Finset (GhostTrotterEdge V E V M) :=
  univ.filter fun i => match i with
    | .inl (.inl (e,_)) => s e = x ∨ d e = x
    | .inl (.inr _) => False
    | .inr (y,_) => y = x

def column (x : V) : Set (GhostTrotterVertex V M) :=
  {z | match z with
    | .inl (y,_) => y = x
    | .inr _ => False}

theorem ghost_cut (x : V) :
    ∀ i ∉ around s d M x, ghostTrotterSrc s id i ∈ column M x ↔
      ghostTrotterDst d i ∈ column M x := by
  rintro ((⟨e,t⟩ | ⟨y,t⟩) | ⟨y,t⟩) hi
  · have h : ¬ (s e = x ∨ d e = x) := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ⟨fun he => (h (.inl he)).elim,fun he => (h (.inr he)).elim⟩
  · exact Iff.rfl
  · exact ⟨fun he => (hi (mem_filter.mpr ⟨mem_univ _,he⟩)).elim, fun he => False.elim he⟩

theorem around_sum (x : V) (f : GhostTrotterEdge V E V M → ℝ) :
    ∑ i ∈ around s d M x, f i =
      (∑ e ∈ univ.filter (fun e => s e = x ∨ d e = x), ∑ t, f (.inl (.inl (e,t)))) +
        ∑ t, f (.inr (x,t)) := by
  rw [around,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_filter]
  simp only [ite_false,sum_const_zero,add_zero]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    by_cases he : s e = x ∨ d e = x <;> simp [he]
  · rw [sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp

theorem around_cost (x : V) (K g h : ℝ) :
    (∑ i ∈ around s d M x, ghostTrotterStrength M (fun _ => K) g (fun _ => h) i) =
      ((univ.filter (fun e => s e = x ∨ d e = x)).card : ℝ) * K + h := by
  rw [around_sum]
  simp only [ghostTrotterStrength,graphFKCoupling,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]

omit [Fintype E] [Fintype V] in
theorem ghost_strict {K g h : ℝ} (hK : 0 < K) (hg : 0 < g) (hh : 0 < h) :
    ∀ i : GhostTrotterEdge V E V M, 0 <
      ghostTrotterStrength M (fun _ => K) g (fun _ => h) i := by
  rintro (i|⟨x,t⟩)
  · exact mesh_strict _ (fun _ => hK) M hg i
  · exact div_pos hh (by positivity)

theorem around_total (f : GhostTrotterEdge V E V M → ℝ) (hf : 0 ≤ f) :
    (∑ x, ∑ i ∈ around s d M x, f i) ≤
      2 * (∑ z, f (.inl (.inl z))) + ∑ z, f (.inr z) := by
  simp only [around_sum,sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine add_le_add_left ?_ _
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  let P := ∑ t, f (.inl (.inl (e,t)))
  have hP : 0 ≤ P := sum_nonneg fun i _ => hf _
  calc
    _ ≤ ∑ x, ((if s e = x then P else 0) + (if d e = x then P else 0)) := by
      refine sum_le_sum fun x _ => ?_
      change (if s e = x ∨ d e = x then P else 0) ≤ _
      by_cases hs : s e = x <;> by_cases hd : d e = x <;> simp [hs,hd,hP]
    _ = _ := by rw [sum_add_distrib,two_mul]; simp [P]

end TFIMCKG.Sharpness
