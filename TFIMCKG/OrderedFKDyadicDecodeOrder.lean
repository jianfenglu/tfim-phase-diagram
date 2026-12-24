module
public import TFIMCKG.OrderedFKDyadicBranchDecode

/-! Exact round-trip between decoded times and valid occupied cells,
and comparison in the original FK bridge-occupation/death-vacancy
partial order. Inclusion is not inferred from mere time convergence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical Topology

variable {Γ : Type}

def orderedFKDecodedTimes (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a : Γ) :
    Set ℝ :=
  {t | ∀ n,∃ i : Fin (2^n),
    C∈orderedFKCodeOccupied isDeath a n i.val ∧ t∈orderedFKDyadicCell n i.val}

theorem orderedFKDyadicCell_index_unique (n i j : ℕ) {t : ℝ}
    (hi : t∈orderedFKDyadicCell n i) (hj : t∈orderedFKDyadicCell n j) : i=j := by
  by_contra h
  have H (a b : ℕ) (hab : a<b) (ha : t∈orderedFKDyadicCell n a)
      (hb : t∈orderedFKDyadicCell n b) : False := by
    have hab' : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    have hc := div_le_div_of_nonneg_right hab' (by positivity : 0≤(2:ℝ)^n)
    exact (not_lt_of_ge (hc.trans hb.1)) ha.2
  rcases lt_or_gt_of_ne h with h|h
  · exact H i j h hi hj
  · exact H j i h hj hi

theorem orderedFKCodeOccupied_ancestor
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (H : OrderedFKDyadicConsistent isDeath C) (a : Γ) (n d : ℕ) {t : ℝ} :
    ∀ i : ℕ,i<2^(n+d) → C∈orderedFKCodeOccupied isDeath a (n+d) i →
    t∈orderedFKDyadicCell (n+d) i →
    ∃ j : Fin (2^n),C∈orderedFKCodeOccupied isDeath a n j.val ∧
      t∈orderedFKDyadicCell n j.val := by
  induction d with
  | zero =>
    intro i hi ho ht
    exact ⟨⟨i,hi⟩,ho,ht⟩
  | succ d ih =>
    intro i hi ho ht
    let j := i/2
    have he : i=2*j ∨ i=2*j+1 := by
      have hh := Nat.mod_add_div i 2
      have hmod := Nat.mod_lt i (by norm_num : 0<2)
      dsimp [j]
      omega
    have hj : j<2^(n+d) := by
      rw [show n+(d+1)=n+d+1 by omega,pow_succ] at hi
      rcases he with he|he <;> omega
    apply ih j hj
    · apply (orderedFKCodeOccupied_parent isDeath C H a (n+d) j).2
      rcases he with he|he
      · exact Or.inl (he ▸ ho)
      · exact Or.inr (he ▸ ho)
    · rw [orderedFKDyadicCell_children]
      rcases he with he|he
      · exact Or.inl (he ▸ ht)
      · exact Or.inr (he ▸ ht)

theorem orderedFKDecodedTimes_from_occupied
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (H : OrderedFKDyadicConsistent isDeath C) (a : Γ)
    (hAvoid : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (N i : ℕ) (hi : i<2^N) (ho : C∈orderedFKCodeOccupied isDeath a N i) :
    ∃ t : ℝ,t∈orderedFKDecodedTimes isDeath C a ∧ t∈orderedFKDyadicCell N i := by
  let j := orderedFKCodeDyadicBranchFrom isDeath C a N i
  have hB : OrderedFKDyadicBranch isDeath C a N j :=
    orderedFKCodeDyadicBranchFrom_valid isDeath C H a N i hi ho
  refine ⟨orderedFKDyadicBranchTime N j,?_,orderedFKDyadicBranchTime_mem hB hAvoid 0⟩
  intro n
  apply orderedFKCodeOccupied_ancestor isDeath C H a n N (j n)
  · rw [Nat.add_comm n N]
    exact hB.1 n
  · rw [Nat.add_comm n N]
    exact hB.2.1 n
  · rw [Nat.add_comm n N]
    exact orderedFKDyadicBranchTime_mem hB hAvoid n

theorem orderedFKCodeOccupied_iff_decoded
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (H : OrderedFKDyadicConsistent isDeath C) (a : Γ)
    (hAvoid : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (n i : ℕ) (hi : i<2^n) :
    C∈orderedFKCodeOccupied isDeath a n i ↔
      ∃ t : ℝ,t∈orderedFKDecodedTimes isDeath C a ∧ t∈orderedFKDyadicCell n i := by
  constructor
  · exact orderedFKDecodedTimes_from_occupied isDeath C H a hAvoid n i hi
  · rintro ⟨t,ht,hti⟩
    obtain ⟨j,hj,htj⟩ := ht n
    exact (orderedFKDyadicCell_index_unique n j.val i htj hti) ▸ hj

/-- Invalid indices encode no marks, so bridge bits are false and death
vacancy bits are true. This condition does not constrain legal bins. -/
def OrderedFKDyadicZeroPad (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) : Prop :=
  ∀ a n i,2^n ≤ i → C (a,n,i)=isDeath a

theorem orderedFKDecode_monotone_bridge (isDeath : Γ→Bool)
    (C D : OrderedFKDyadicIndex Γ→Bool) (H : C≤D) (a : Γ) (ha : isDeath a=false) :
    orderedFKDecodedTimes isDeath C a⊆orderedFKDecodedTimes isDeath D a := by
  intro t ht n
  obtain ⟨i,hoi,hcell⟩ := ht n
  refine ⟨i,?_,hcell⟩
  change C (a,n,i.val)= !isDeath a at hoi
  change D (a,n,i.val)= !isDeath a
  simp only [ha,Bool.not_false] at hoi ⊢
  have h := H (a,n,i.val)
  cases hd : D (a,n,i.val) <;> simp [hoi,hd] at h ⊢
  exact (by decide : ¬(true ≤ false)) h

theorem orderedFKDecode_antitone_death (isDeath : Γ→Bool)
    (C D : OrderedFKDyadicIndex Γ→Bool) (H : C≤D) (a : Γ) (ha : isDeath a=true) :
    orderedFKDecodedTimes isDeath D a⊆orderedFKDecodedTimes isDeath C a := by
  intro t ht n
  obtain ⟨i,hoi,hcell⟩ := ht n
  refine ⟨i,?_,hcell⟩
  change D (a,n,i.val)= !isDeath a at hoi
  change C (a,n,i.val)= !isDeath a
  simp only [ha,Bool.not_true] at hoi ⊢
  have h := H (a,n,i.val)
  cases hc : C (a,n,i.val) <;> simp [hoi,hc] at h ⊢
  exact (by decide : ¬(true ≤ false)) h

theorem orderedFKDecode_order_iff (isDeath : Γ→Bool) (C D : OrderedFKDyadicIndex Γ→Bool)
    (hC : OrderedFKDyadicConsistent isDeath C) (hD : OrderedFKDyadicConsistent isDeath D)
    (pC : OrderedFKDyadicZeroPad isDeath C) (pD : OrderedFKDyadicZeroPad isDeath D)
    (eC : ∀ a n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (eD : ∀ a n k,∀ᶠ m in atTop,D∉orderedFKDyadicEndpointEvent isDeath a n k m) :
    C≤D ↔ (∀ a,isDeath a=false → orderedFKDecodedTimes isDeath C a⊆orderedFKDecodedTimes isDeath D a) ∧
      (∀ a,isDeath a=true → orderedFKDecodedTimes isDeath D a⊆orderedFKDecodedTimes isDeath C a) := by
  constructor
  · intro h
    exact ⟨orderedFKDecode_monotone_bridge isDeath C D h,orderedFKDecode_antitone_death isDeath C D h⟩
  · rintro ⟨hb,hd⟩ ⟨a,n,i⟩
    by_cases hi : i<2^n
    · have H₁ := orderedFKCodeOccupied_iff_decoded isDeath C hC a (eC a) n i hi
      have H₂ := orderedFKCodeOccupied_iff_decoded isDeath D hD a (eD a) n i hi
      have hf (ha : isDeath a=false) : C (a,n,i)=true → D (a,n,i)=true := by
        intro h
        have ho : C∈orderedFKCodeOccupied isDeath a n i := by simpa [orderedFKCodeOccupied,ha] using h
        obtain ⟨t,ht,hcell⟩ := H₁.mp ho
        have hh := H₂.mpr ⟨t,hb a ha ht,hcell⟩
        simpa [orderedFKCodeOccupied,ha] using hh
      have hg (ha : isDeath a=true) : D (a,n,i)=false → C (a,n,i)=false := by
        intro h
        have ho : D∈orderedFKCodeOccupied isDeath a n i := by simpa [orderedFKCodeOccupied,ha] using h
        obtain ⟨t,ht,hcell⟩ := H₂.mp ho
        have hh := H₁.mpr ⟨t,hd a ha ht,hcell⟩
        simpa [orderedFKCodeOccupied,ha] using hh
      cases ha : isDeath a
      · cases hc : C (a,n,i)
        · exact Bool.false_le _
        · rw [hf ha hc]
      · cases hd' : D (a,n,i)
        · rw [hg ha hd']
        · exact Bool.le_true _
    · rw [pC a n i (le_of_not_gt hi),pD a n i (le_of_not_gt hi)]

end TFIMCKG
