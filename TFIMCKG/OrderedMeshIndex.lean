module

public import TFIMCKG.OrderedMarkedMesh

/-! Relate the expanded marked circle to the ordinary uniform time mesh
Fin(N+1). The harmless terminal marker is an additional mesh endpoint;
marks at time zero remain genuine marks, not excluded exceptions. -/
@[expose] public noncomputable section
namespace TFIMCKG

section Index
variable {N L : ℕ}

def meshMarkedLower (m : Fin (L+1) → Fin (N+1)) (i : Fin (L+1)) : ℕ :=
  if h : i.val = 0 then 0 else (m ⟨i.val-1,by omega⟩).val+1

def meshMarkedLength (m : Fin (L+1) → Fin (N+1)) (i : Fin (L+1)) : ℕ :=
  (m i).val - meshMarkedLower m i

private theorem meshMarkedLower_le (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (i : Fin (L+1)) : meshMarkedLower m i ≤ (m i).val := by
  unfold meshMarkedLower
  split_ifs with hi
  · omega
  · have hlt := hm (show (⟨i.val-1,by omega⟩ : Fin (L+1)) < i from by
      change i.val-1 < i.val; omega)
    change (m ⟨i.val-1,by omega⟩).val < (m i).val at hlt
    omega

/-- Uniform mesh location of a bin inside the ragged cyclic phase model. -/
def meshMarkedEmbed (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (z : ExpandedTime (meshMarkedLength m)) : Fin (N+1) :=
  ⟨meshMarkedLower m z.1 + z.2.val,by
    have h := meshMarkedLower_le m hm z.1
    have hh := z.2.isLt
    have hi := (m z.1).isLt
    unfold meshMarkedLength at hh
    omega⟩

theorem meshMarkedEmbed_last (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (i : Fin (L+1)) :
    meshMarkedEmbed m hm ⟨i,Fin.last (meshMarkedLength m i)⟩ = m i := by
  apply Fin.ext
  change meshMarkedLower m i + meshMarkedLength m i = (m i).val
  unfold meshMarkedLength
  exact Nat.add_sub_of_le (meshMarkedLower_le m hm i)

theorem meshMarkedEmbed_injective (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m) :
    Function.Injective (meshMarkedEmbed m hm) := by
  let f := meshMarkedEmbed m hm
  have ht (i : Fin (L+1)) (j : Fin (meshMarkedLength m i+1)) :
      (f ⟨i,j⟩).val ≤ (m i).val := by
    have hi := meshMarkedLower_le m hm i
    have hj := j.isLt
    unfold meshMarkedLength at hj
    change meshMarkedLower m i + j.val ≤ (m i).val
    omega
  have hs (i k : Fin (L+1)) (h : i < k) : (m i).val < meshMarkedLower m k := by
    have hh : k.val ≠ 0 := by have : i.val < k.val := h; omega
    simp only [meshMarkedLower,dite_eq_right hh]
    have hi : i ≤ (⟨k.val-1,by omega⟩ : Fin (L+1)) := by
      change i.val ≤ k.val-1; have : i.val < k.val := h; omega
    exact Nat.lt_succ_of_le (hm.monotone hi)
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change f ⟨i,j⟩ = f ⟨k,l⟩ at h
  have hval := congrArg Fin.val h
  rcases lt_trichotomy i k with hik|rfl|hki
  · have hu := (ht i j).trans_lt (hs i k hik)
    change meshMarkedLower m i + j.val = meshMarkedLower m k + l.val at hval
    change meshMarkedLower m i + j.val < meshMarkedLower m k at hu
    omega
  · have hjl : j = l := by
      apply Fin.ext
      change meshMarkedLower m i+j.val = meshMarkedLower m i+l.val at hval
      omega
    rw [hjl]
  · have hu := (ht k l).trans_lt (hs k i hki)
    change meshMarkedLower m i + j.val = meshMarkedLower m k + l.val at hval
    change meshMarkedLower m k + l.val < meshMarkedLower m i at hu
    omega

theorem meshMarkedEmbed_surjective (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L) = Fin.last N) :
    Function.Surjective (meshMarkedEmbed m hm) := by
  intro q
  let h : ℕ → Prop := fun n => ∃ hn : n < L+1, q.val ≤ (m ⟨n,hn⟩).val
  have hv : ∃ n, h n := ⟨L,by omega,by
    change q.val ≤ (m (Fin.last L)).val
    rw [hmax]
    have hq := q.isLt
    simpa using Nat.le_of_lt_succ hq⟩
  let n := Nat.find hv
  obtain ⟨hnt,hnq⟩ := Nat.find_spec hv
  let i : Fin (L+1) := ⟨n,hnt⟩
  have hhi : q.val ≤ (m i).val := hnq
  have hlo : meshMarkedLower m i ≤ q.val := by
    unfold meshMarkedLower
    split_ifs with hi
    · omega
    · by_contra hp
      have hx : h (i.val-1) := ⟨by omega,by omega⟩
      have hy := Nat.find_min' hv hx
      change i.val ≤ i.val-1 at hy
      omega
  let j : Fin (meshMarkedLength m i+1) := ⟨q.val-meshMarkedLower m i,by
    unfold meshMarkedLength; omega⟩
  refine ⟨⟨i,j⟩,Fin.ext ?_⟩
  change meshMarkedLower m i + (q.val-meshMarkedLower m i) = q.val
  exact Nat.add_sub_of_le hlo

/-- The ordinal indexing includes the sentinel at the last physical bin.
Consequently no wraparound ambiguity remains in the successor relation. -/
def meshMarkedEquiv (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L) = Fin.last N) :
    ExpandedTime (meshMarkedLength m) ≃ Fin (N+1) :=
  Equiv.ofBijective (meshMarkedEmbed m hm) ⟨meshMarkedEmbed_injective m hm,
    meshMarkedEmbed_surjective m hm hmax⟩

theorem meshMarkedEmbed_succ (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L) = Fin.last N) (z : ExpandedTime (meshMarkedLength m)) :
    meshMarkedEmbed m hm (expandedMarkedNext (meshMarkedLength m) (fun i => i+1) z) =
      meshMarkedEmbed m hm z + 1 := by
  obtain ⟨i,j⟩ := z
  by_cases hj : j.val < meshMarkedLength m i
  · have hx : expandedMarkedNext (meshMarkedLength m) (fun i => i+1) ⟨i,j⟩ =
        ⟨i,⟨j.val+1,by omega⟩⟩ := by
      unfold expandedMarkedNext
      exact dite_eq_left hj
    rw [hx]
    apply Fin.ext
    change meshMarkedLower m i + (j.val+1) = (meshMarkedLower m i+j.val + ((1 : Fin (N+1)).val)) % (N+1)
    have htop := (m i).isLt
    have hlo := meshMarkedLower_le m hm i
    unfold meshMarkedLength at hj
    have hNz : 1 < N+1 := by omega
    rw [Fin.val_one', Nat.mod_eq_of_lt hNz, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hj' : j = Fin.last (meshMarkedLength m i) := by
      apply Fin.ext; have h := j.isLt; simp; omega
    subst j
    have hx : expandedMarkedNext (meshMarkedLength m) (fun i => i+1)
        ⟨i,Fin.last (meshMarkedLength m i)⟩ = ⟨i+1,0⟩ := by
      unfold expandedMarkedNext
      apply dite_eq_right
      exact Nat.lt_irrefl _
    rw [hx,meshMarkedEmbed_last]
    apply Fin.ext
    change meshMarkedLower m (i+1) + 0 = ((m i).val + ((1 : Fin (N+1)).val)) % (N+1)
    rw [Fin.val_one']
    by_cases hi : i = Fin.last L
    · subst i
      rw [hmax]
      have hwrap : (Fin.last L + 1 : Fin (L+1)) = 0 := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_last,Fin.val_one',Fin.val_zero]
        rcases L with _|L
        · rfl
        · rw [Nat.mod_eq_of_lt (by omega : 1 < L+1+1), show L+1+1 = (L+1)+1 by omega, Nat.mod_self]
      rw [hwrap]
      simp only [meshMarkedLower,Fin.val_zero,Fin.val_last]
      simp
    · have hi' : i.val < L := by
        have h := i.isLt
        have h' : i.val ≠ L := fun eq => hi (Fin.ext eq)
        omega
      have hL (h : L = 0) : False := by omega
      have hi₁ : (i+1).val = i.val+1 := by
        simp only [Fin.val_add,Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < L+1),Nat.mod_eq_of_lt (by omega)]
      have hN : (m i).val < N := by
        have h := hm (show i < Fin.last L from hi')
        rw [hmax] at h
        exact h
      have hlow : meshMarkedLower m (i+1) = (m i).val+1 := by
        rw [meshMarkedLower]
        rw [dite_eq_right (by omega : (i+1).val ≠ 0)]
        have he : (⟨(i+1).val-1,by omega⟩ : Fin (L+1)) = i := by
          apply Fin.ext
          change (i+1).val-1 = i.val
          omega
        rw [he]
      rw [hlow,Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < N+1), Nat.mod_eq_of_lt (by omega)]

end Index
end TFIMCKG
