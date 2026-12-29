module

public import TFIMCKG.OrderedFKCoarseOccupancyPairMesh
public import TFIMCKG.OrderedFKDyadicNativeConnectivity

/-!
# Dyadic blocks in an aligned Trotter mesh

When the fine time circle has 2^n w links, each level n dyadic code
reads exactly w consecutive links. Times are rounded to the beginning
of the fine cell, including at dyadic boundaries.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical Fin.NatCast

abbrev band (M n j : ℕ) :=
  orderedFKTimeCutCells M ((j:ℝ)/2^n) (((j:ℝ)+1)/2^n)

def index (n : ℕ) (t : ℝ) : ℕ := (halfOpenCircleCell (orderedFKDyadicMeshSize n) t).val

theorem index_lt (n : ℕ) (t : ℝ) : index n t < 2^n := by
  rw [← orderedFKDyadicMeshSize_succ]
  exact Fin.isLt _

variable {M n w j : ℕ}

theorem width_pos (hM : M+1 = 2^n*w) : 0 < w := by
  by_contra! hw
  rw [show w = 0 by omega, mul_zero] at hM
  omega

private theorem aligned_cut (hM : M+1 = 2^n*w) (j : ℕ) :
    fkTimeBin (M+1) ((j:ℝ)/2^n) = ((j*w:ℕ):ℤ) := by
  have h : ((M+1:ℕ):ℝ) * ((j:ℝ)/2^n) = ((j*w:ℕ):ℝ) := by
    rw [hM]
    push_cast
    field_simp
  rw [fkTimeBin, h, Int.floor_natCast]

theorem mem_band (hM : M+1 = 2^n*w) (j : ℕ) (i : Fin (M+1)) :
    i ∈ band M n j ↔ j*w ≤ i.val ∧ i.val < (j+1)*w := by
  simp only [band, orderedFKTimeCutCells, Finset.mem_filter, Finset.mem_univ, true_and,
    ← Nat.cast_add_one, aligned_cut hM]
  omega

theorem band_card (hM : M+1 = 2^n*w) (hj : j < 2^n) : (band M n j).card = w := by
  have he : (j+1)*w ≤ M+1 := hM ▸ Nat.mul_le_mul_right w hj
  have hc : (band M n j).image Fin.val = Finset.Ico (j*w) ((j+1)*w) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Ico, mem_band hM]
    exact ⟨fun ⟨i, hi, hi'⟩ => hi' ▸ hi, fun h => ⟨⟨k, h.2.trans_le he⟩, h, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hc, Nat.card_Ico, Nat.succ_mul]
  omega

theorem band_cast (hM : M+1 = 2^n*w) (hj : j < 2^n) {k : ℕ}
    (hl : j*w ≤ k) (hr : k < (j+1)*w) :
    (k : Fin (M+1)) ∈ band M n j ∧ (k : Fin (M+1)).val = k := by
  have he : (j+1)*w ≤ M+1 := hM ▸ Nat.mul_le_mul_right w hj
  rw [mem_band hM, Fin.val_natCast, Nat.mod_eq_of_lt (hr.trans_le he)]
  exact ⟨⟨hl, hr⟩, rfl⟩

theorem band_disjoint (hM : M+1 = 2^n*w) {k : ℕ} (hne : j ≠ k) :
    Disjoint (band M n j) (band M n k) := by
  refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
  rw [mem_band hM] at h₁ h₂
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt_of_ge h₂.1) (h₁.2.trans_le (Nat.mul_le_mul_right w h))
  · exact (not_lt_of_ge h₁.1) (h₂.2.trans_le (Nat.mul_le_mul_right w h))

theorem index_mem (hM : M+1 = 2^n*w) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    halfOpenCircleCell M t ∈ band M n (index n t) := by
  have hu : t ∈ orderedFKDyadicCell n (index n t) :=
    (orderedFKDyadicHalfOpenCell_iff n ht _).mp rfl
  unfold orderedFKDyadicCell at hu
  simp only [band, orderedFKTimeCutCells, Finset.mem_filter, Finset.mem_univ, true_and,
    orderedHalfOpenCircleCell_intVal ht]
  refine ⟨Int.floor_mono (mul_le_mul_of_nonneg_left hu.1 (by positivity)), ?_⟩
  rw [← Nat.cast_add_one, aligned_cut hM]
  unfold fkTimeBin
  rw [Int.floor_lt]
  have hv := mul_lt_mul_of_pos_left hu.2 (show 0 < ((M+1:ℕ):ℝ) by positivity)
  refine hv.trans_eq ?_
  rw [hM]
  push_cast
  field_simp


/-- More than one time link marked in the same coarse block. -/
def twice (D : Fin (M+1) → Prop) (n j : ℕ) : Prop :=
  ∃ i ∈ band M n j, ∃ k ∈ band M n j, i ≠ k ∧ D i ∧ D k

private theorem ticks (q : Fin (M+1) → Bool) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k : ℕ, a ≤ k → k < b → q k = q ((k : Fin (M+1)) + 1)) :
    q a = q b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [Nat.cast_add_one]
    exact (ih fun k hk h' => h k hk (by omega)).trans (h b hb (by omega))

theorem band_start (q : Fin (M+1) → Bool) (hM : M+1 = 2^n*w) (hj : j < 2^n)
    (hc : ∀ i ∈ band M n j, q i = q (i+1)) (i : Fin (M+1)) (hi : i ∈ band M n j) :
    q ((j*w : ℕ) : Fin (M+1)) = q i := by
  rw [mem_band hM] at hi
  have H := ticks q hi.1 fun k hk hk' =>
    hc _ (band_cast hM hj hk (hk'.trans hi.2)).1
  simpa using H

theorem band_agrees_iff (q : Fin (M+1) → Bool) (D : Fin (M+1) → Prop)
    (hM : M+1 = 2^n*w) (hj : j < 2^n)
    (hD : ∀ i, q i ≠ q (i+1) → D i) (hu : ¬ twice D n j) :
    (∀ i ∈ band M n j, q i = q (i+1)) ↔
      q ((j*w : ℕ) : Fin (M+1)) = q (((j+1)*w : ℕ) : Fin (M+1)) := by
  constructor
  · exact fun h => ticks q (Nat.mul_le_mul_right w (Nat.le_succ j))
      fun k hk hk' => h _ (band_cast hM hj hk hk').1
  intro he i hi
  by_contra hn
  obtain ⟨hl,hr⟩ := (mem_band hM j i).mp hi
  have hd (k : ℕ) (hk : j*w ≤ k) (hk' : k < (j+1)*w) (hne : i.val ≠ k) :
      q k = q ((k : Fin (M+1)) + 1) := by
    obtain ⟨hm, hv⟩ := band_cast hM hj hk hk'
    by_contra h
    exact hu ⟨i, hi, k, hm, fun e => hne ((congrArg Fin.val e).trans hv), hD i hn, hD _ h⟩
  have ha := ticks q hl fun k hk hk' => hd k hk (by omega) (by omega)
  have hb := ticks q (Nat.succ_le_iff.mpr hr) fun k hk hk' => hd k (by omega) hk' (by omega)
  simp only [Nat.cast_add_one, Fin.cast_val_eq_self] at ha hb
  exact hn (ha.symm.trans (he.trans hb.symm))

end TFIMCKG.Unique
