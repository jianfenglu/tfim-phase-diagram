module
public import TFIMCKG.DisorderedCoinAddress
public import Mathlib.Data.Finset.Sort
/-! Enumerate the fixed complete tape by nondecreasing generation,
without letting the outcome of any unused coin affect the work list. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedBreadthFirstOrder {A : Type*} [Fintype A] (depth : A→ℕ) :
    ∃ e : Fin (Fintype.card A) ≃ A, Monotone (depth ∘ e) := by
  let N := Fintype.card A
  let code : A ≃ Fin N := Fintype.equivFin A
  let score (a : A) : ℕ := (code a).val+N*depth a
  have hPos (a : A) : 0<N := Nat.zero_lt_of_lt (code a).isLt
  have hScore (a : A) : score a / N = depth a := by
    unfold score
    rw [Nat.add_mul_div_left _ _ (hPos a),Nat.div_eq_of_lt (code a).isLt,zero_add]
  have hinj : Function.Injective score := by
    intro a b h
    have hD := congrArg (fun j=>j/N) h
    rw [hScore,hScore] at hD
    apply code.injective
    apply Fin.ext
    dsimp only [score] at h
    rw [hD] at h
    omega
  letI : LinearOrder A := LinearOrder.lift' score hinj
  let s := (Finset.univ : Finset A).sort
  have hlen : s.length=N := by simp [s,N]
  have hbij : Function.Bijective s.get := by
    constructor
    · exact List.Nodup.injective_get (Finset.sort_nodup _ _)
    · intro a
      exact List.get_of_mem ((Finset.mem_sort _).mpr (Finset.mem_univ a))
  let e : Fin N≃A := (finCongr hlen.symm).trans (Equiv.ofBijective s.get hbij)
  refine ⟨e,?_⟩
  intro i j hij
  have hSort : s.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have hi : s.get (Fin.cast hlen.symm i)≤s.get (Fin.cast hlen.symm j) :=
    hSort.rel_get_of_le (by exact hij)
  change score (e i)≤score (e j) at hi
  have hh := Nat.div_le_div_right (c:=N) hi
  simpa only [hScore,Function.comp_apply] using hh

end TFIMCKG
