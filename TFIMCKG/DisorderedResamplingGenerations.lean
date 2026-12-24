module
public import TFIMCKG.DisorderedResamplingForest
/-! Every generation count of a single tree and a forest. Zero
population is absorbing, and the total population is the actual sum
over all generations, as required by the two stopping events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGWGeneration (b : ℕ) : (d j : ℕ)→DisorderedGWTree b d→ℕ
  | _,0,_ => 1
  | 0,_+1,_ => 0
  | _+1,_+1,.inl _ => 0
  | d+1,j+1,.inr fs => ∑ i,disorderedGWGeneration b d j (fs i)

theorem disorderedGWGeneration_last (b d : ℕ) (w : DisorderedGWTree b d) :
    disorderedGWGeneration b d d w=disorderedGWLast b d w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases w with (a|fs)
    · rfl
    · exact Finset.sum_congr rfl (fun i _=>ih (fs i))

theorem disorderedGWGeneration_zero_absorb (b d j : ℕ) (w : DisorderedGWTree b d)
    (h : disorderedGWGeneration b d j w=0) :
    disorderedGWGeneration b d (j+1) w=0 := by
  induction d generalizing j with
  | zero =>
    cases j with
    | zero => simp [disorderedGWGeneration] at h
    | succ j => rfl
  | succ d ih =>
    cases j with
    | zero => simp [disorderedGWGeneration] at h
    | succ j =>
      rcases w with (a|fs)
      · rfl
      · change (∑ i,disorderedGWGeneration b d j (fs i))=0 at h
        change (∑ i,disorderedGWGeneration b d (j+1) (fs i))=0
        exact Finset.sum_eq_zero (fun i _=>ih j (fs i) (by
          have hh := Finset.single_le_sum (s:=Finset.univ)
            (f:=fun i=>disorderedGWGeneration b d j (fs i)) (fun i _=>Nat.zero_le _) (Finset.mem_univ i)
          omega))

theorem disorderedGWGeneration_sum (b d : ℕ) (w : DisorderedGWTree b d) :
    (∑ j : Fin (d+1),disorderedGWGeneration b d j.val w)=disorderedGWTotal b d w := by
  induction d with
  | zero => simp [disorderedGWGeneration,disorderedGWTotal]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    rcases w with (a|fs)
    · simp [disorderedGWGeneration,disorderedGWTotal]
    · simp only [Fin.val_zero,Fin.val_succ,disorderedGWGeneration,disorderedGWTotal]
      rw [Finset.sum_comm]
      simp_rw [ih]

def disorderedGWForestGeneration (b d k : ℕ) (j : ℕ) (w : DisorderedGWForest b d k) : ℕ :=
  ∑ i,disorderedGWGeneration b d j (w i)

theorem disorderedGWForestGeneration_zero_absorb (b d k j : ℕ)
    (w : DisorderedGWForest b d k) (h : disorderedGWForestGeneration b d k j w=0) :
    disorderedGWForestGeneration b d k (j+1) w=0 := by
  unfold disorderedGWForestGeneration at h ⊢
  exact Finset.sum_eq_zero (fun i _=>disorderedGWGeneration_zero_absorb b d j (w i) (by
    have hh := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i=>disorderedGWGeneration b d j (w i)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    omega))

theorem disorderedGWForestGeneration_survival_backwards (b d k i j : ℕ) (hij : i≤j)
    (w : DisorderedGWForest b d k) (h : 0<disorderedGWForestGeneration b d k j w) :
    0<disorderedGWForestGeneration b d k i w := by
  contrapose! h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction q with
  | zero => simpa using h
  | succ q ih =>
    have hh := disorderedGWForestGeneration_zero_absorb b d k (i+q) w (Nat.eq_zero_of_le_zero (ih (by omega)))
    rw [show i+(q+1)=i+q+1 by omega,hh]

theorem disorderedGWForestGeneration_sum (b d k : ℕ) (w : DisorderedGWForest b d k) :
    (∑ j : Fin (d+1), disorderedGWForestGeneration b d k j.val w) = disorderedGWForestTotal b d k w := by
  unfold disorderedGWForestGeneration disorderedGWForestTotal
  rw [Finset.sum_comm]
  simp_rw [disorderedGWGeneration_sum]

end TFIMCKG
