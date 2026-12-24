module

public import TFIMCKG.NewResults.Walls.Chart

/-!
# A variable interval with two fixed end columns

The right end may be the first column on a periodic axis. Even if
the interval is a single column, both incidences are present.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- A nonwrapping part of the overlap on the long axis. -/
structure WallBand (n : ℕ) (c : Boundary) (w : ℕ) where
  start : ℕ
  pos : 0 < start
  length : 0 < w
  room : w + 2 ≤ n
  fits : start + w ≤ n
  inside : c = .free → start + w < n

namespace WallBand
variable {n w : ℕ} {c : Boundary} (R : WallBand n c w)

def posEmb : Fin w ↪ Fin n :=
  (Fin.natAddEmb R.start).trans (Fin.castLEEmb R.fits)

@[simp] theorem posEmb_val (i : Fin w) : (R.posEmb i).val = R.start + i.val := rfl

theorem mem_range (k : Fin n) :
    k ∈ Set.range R.posEmb ↔ R.start ≤ k.val ∧ k.val < R.start + w := by
  refine ⟨?_,fun h => ⟨⟨k.val - R.start,by omega⟩,Fin.ext ?_⟩⟩
  · rintro ⟨i,rfl⟩
    rw [posEmb_val]
    omega
  · rw [posEmb_val]
    exact Nat.add_sub_of_le h.1

def left : Fin n := ⟨R.start - 1,by have := R.fits; have := R.length; omega⟩

def right : Fin n :=
  ⟨if R.start + w = n then 0 else R.start + w,by
    have := R.fits; have := R.room; split <;> omega⟩

private theorem step (k : Fin n) :
    (k.val + 1) % n = if k.val + 1 = n then 0 else k.val + 1 := by
  split
  · rename_i h; rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem neighbor_iff (i : Fin w) (k : Fin n) :
    coordinateNeighbor c (R.posEmb i) k = true ↔
      (R.start ≤ k.val ∧ k.val < R.start + w ∧
        (R.start + i.val + 1 = k.val ∨ k.val + 1 = R.start + i.val)) ∨
      (i.val = 0 ∧ k = R.left) ∨ (i.val+1 = w ∧ k = R.right) := by
  have := R.fits
  have := R.pos
  have := R.room
  cases c
  · have := R.inside rfl
    rw [coordinateNeighbor, decide_eq_true_eq]
    simp only [Fin.ext_iff,left,right,posEmb_val]
    split <;> omega
  · rw [coordinateNeighbor,decide_eq_true_eq,step,step]
    simp only [Fin.ext_iff,left,right,posEmb_val]
    by_cases he : R.start + i.val + 1 = n <;> by_cases hf : k.val + 1 = n <;>
      by_cases hg : R.start + w = n <;>
      simp only [he,hf,hg,↓reduceIte] <;> omega

theorem neighbor_posEmb (i j : Fin w) :
    coordinateNeighbor c (R.posEmb i) (R.posEmb j) = coordinateNeighbor .free i j := by
  have := R.fits
  have := R.pos
  rw [Bool.eq_iff_iff,neighbor_iff]
  simp only [coordinateNeighbor,decide_eq_true_eq,Fin.ext_iff,left,right,posEmb_val]
  split <;> omega

theorem sum_neighbor (i : Fin w) (f : Fin n → ℝ) :
    (∑ k, if coordinateNeighbor c (R.posEmb i) k then f k else 0) =
      (∑ j, if coordinateNeighbor .free i j then f (R.posEmb j) else 0) +
      (if i.val = 0 then f R.left else 0) +
      (if i.val + 1 = w then f R.right else 0) := by
  let G (k : Fin n) := if coordinateNeighbor c (R.posEmb i) k then f k else 0
  let T := Finset.univ.map R.posEmb
  have hmap : (∑ k ∈ T, G k) =
      ∑ j, if coordinateNeighbor .free i j then f (R.posEmb j) else 0 := by
    simp only [T,Finset.sum_map,G,neighbor_posEmb]
  let F (k : Fin n) := if k ∈ T then G k else 0
  have hsum : (∑ k, F k) = ∑ k ∈ T, G k := by
    simp only [F,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have he (k : Fin n) : G k = F k +
      (if k = R.left then if i.val = 0 then f R.left else 0 else 0) +
      (if k = R.right then if i.val + 1 = w then f R.right else 0 else 0) := by
    have ht (x : Fin n) : x ∈ T ↔ R.start ≤ x.val ∧ x.val < R.start + w := by
      simpa [T,Set.mem_range] using R.mem_range x
    have h := R.pos
    have h' := R.length
    have h'' := R.room
    have ht₁ : R.left ∉ T := by
      rw [ht]
      simp only [left]; omega
    have ht₂ : R.right ∉ T := by
      rw [ht]; simp only [right]
      split <;> omega
    have hne : R.left ≠ R.right := by
      simp only [ne_eq,Fin.ext_iff,left,right]
      split <;> omega
    by_cases hl : k = R.left
    · subst k
      simp [F,ht₁,hne,G,neighbor_iff,← and_assoc,← ht]
    by_cases hr : k = R.right
    · subst k
      simp [F,ht₂,hne.symm,G,neighbor_iff,← and_assoc,← ht]
    by_cases hk : k ∈ T
    · simp [F,hk,hl,hr]
    · have ho := mt (ht k).mpr hk
      simp [F,hk,hl,hr,G,neighbor_iff,and_assoc.symm,ho]
  change (∑ k, G k) = _
  simp only [he,Finset.sum_add_distrib,Fintype.sum_ite_eq']
  rw [hsum,hmap]

end WallBand

end TFIMCKG
