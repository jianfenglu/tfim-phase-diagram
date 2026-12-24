module
public import TFIMCKG.OrderedFKDyadicMomentConsequences
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Occupied dyadic branches using the physical vacancy/occupation sign.
The both-sided endpoint event prevents phantom branches in half-open
cells. The geometric part does not assert any probabilistic input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical Topology

variable {Γ : Type}

theorem orderedFKCodeOccupied_parent (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (H : OrderedFKDyadicConsistent isDeath C) (a : Γ) (n i : ℕ) :
    C∈orderedFKCodeOccupied isDeath a n i ↔
      C∈orderedFKCodeOccupied isDeath a (n+1) (2*i) ∨
      C∈orderedFKCodeOccupied isDeath a (n+1) (2*i+1) := by
  change C (a,n,i)= !isDeath a ↔ C (a,n+1,2*i)= !isDeath a ∨ C (a,n+1,2*i+1)= !isDeath a
  rw [H a n i]
  cases isDeath a <;> cases C (a,n+1,2*i) <;> cases C (a,n+1,2*i+1) <;> decide

theorem orderedFKCodeOccupied_children_exclusive (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (a : Γ) (n i : ℕ) (hi : i<2^n)
    (H : C∉orderedFKDyadicPairEvent isDeath a a 1 (n+1)) :
    ¬(C∈orderedFKCodeOccupied isDeath a (n+1) (2*i) ∧
      C∈orderedFKCodeOccupied isDeath a (n+1) (2*i+1)) := by
  rintro ⟨hL,hR⟩
  apply H
  have hLt : 2*i<2^(n+1) := by rw [pow_succ]; omega
  unfold orderedFKDyadicPairEvent
  refine Set.mem_iUnion.mpr ⟨⟨2*i,hLt⟩,?_⟩
  have hne : (a,2*i)≠(a,2*i+1) := by
    intro h
    have hh := congrArg Prod.snd h
    omega
  simp only [ite_eq_right hne]
  exact ⟨hL,hR⟩

def OrderedFKDyadicBranch (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (a : Γ) (N : ℕ) (j : ℕ→ℕ) : Prop :=
  (∀ m,j m<2^(N+m)) ∧
  (∀ m,C∈orderedFKCodeOccupied isDeath a (N+m) (j m)) ∧
  (∀ m,j (m+1)=2*j m ∨ j (m+1)=2*j m+1)

def orderedFKCodeDyadicBranchFrom (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (a : Γ) (N i : ℕ) : ℕ→ℕ
  | 0 => i
  | m+1 =>
    let j := orderedFKCodeDyadicBranchFrom isDeath C a N i m
    if C∈orderedFKCodeOccupied isDeath a (N+m+1) (2*j) then 2*j else 2*j+1

theorem orderedFKCodeDyadicBranchFrom_valid (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (H : OrderedFKDyadicConsistent isDeath C) (a : Γ) (N i : ℕ) (hi : i<2^N)
    (hC : C∈orderedFKCodeOccupied isDeath a N i) :
    OrderedFKDyadicBranch isDeath C a N (orderedFKCodeDyadicBranchFrom isDeath C a N i) := by
  let j := orderedFKCodeDyadicBranchFrom isDeath C a N i
  have hStep (m : ℕ) : j (m+1)=2*j m ∨ j (m+1)=2*j m+1 := by
    by_cases h : C∈orderedFKCodeOccupied isDeath a (N+m+1) (2*j m)
    · exact Or.inl (by simp only [j,orderedFKCodeDyadicBranchFrom,ite_eq_left h])
    · exact Or.inr (by simp only [j,orderedFKCodeDyadicBranchFrom,ite_eq_right h])
  have hFit (m : ℕ) : j m<2^(N+m) := by
    induction m with
    | zero => exact hi
    | succ m ih =>
      rw [show N+(m+1)=N+m+1 by omega,pow_succ]
      rcases hStep m with h|h <;> rw [h] <;> omega
  have hOcc (m : ℕ) : C∈orderedFKCodeOccupied isDeath a (N+m) (j m) := by
    induction m with
    | zero => exact hC
    | succ m ih =>
      rw [show N+(m+1)=N+m+1 by omega]
      have hParent := (orderedFKCodeOccupied_parent isDeath C H a (N+m) (j m)).mp ih
      by_cases h : C∈orderedFKCodeOccupied isDeath a (N+m+1) (2*j m)
      · have he : j (m+1)=2*j m := by
          simp only [j,orderedFKCodeDyadicBranchFrom,ite_eq_left h]
        exact he ▸ h
      · have he : j (m+1)=2*j m+1 := by
          simp only [j,orderedFKCodeDyadicBranchFrom,ite_eq_right h]
        exact he ▸ hParent.resolve_left h
  exact ⟨hFit,hOcc,hStep⟩

def orderedFKDyadicLo (n i : ℕ) : ℝ := (i:ℝ)/(2:ℝ)^n

def orderedFKDyadicHi (n i : ℕ) : ℝ := ((i:ℝ)+1)/(2:ℝ)^n

private theorem orderedFKDyadicEndpoints_child (n i j : ℕ) (hj : j=2*i ∨ j=2*i+1) :
    orderedFKDyadicLo n i≤orderedFKDyadicLo (n+1) j ∧
      orderedFKDyadicHi (n+1) j≤orderedFKDyadicHi n i := by
  have hLo : orderedFKDyadicLo n i=(((2*i:ℕ):ℝ))/(2:ℝ)^(n+1) := by
    unfold orderedFKDyadicLo
    rw [pow_succ]
    push_cast
    field_simp
  have hHi : orderedFKDyadicHi n i=(((2*i+2:ℕ):ℝ))/(2:ℝ)^(n+1) := by
    unfold orderedFKDyadicHi
    rw [pow_succ]
    push_cast
    field_simp
  have h₁ : 2*i≤j := by rcases hj with h|h <;> omega
  have h₂ : j+1≤2*i+2 := by rcases hj with h|h <;> omega
  refine ⟨?_,?_⟩
  · rw [hLo,orderedFKDyadicLo]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h₁
  · rw [hHi,orderedFKDyadicHi]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h₂

def orderedFKDyadicBranchTime (N : ℕ) (j : ℕ→ℕ) : ℝ :=
  ⨆ m : ℕ,orderedFKDyadicLo (N+m) (j m)

theorem orderedFKDyadicBranchTime_closed {isDeath : Γ→Bool} {C : OrderedFKDyadicIndex Γ→Bool}
    {a : Γ} {N : ℕ} {j : ℕ→ℕ} (H : OrderedFKDyadicBranch isDeath C a N j) (m : ℕ) :
    orderedFKDyadicBranchTime N j∈
      Set.Icc (orderedFKDyadicLo (N+m) (j m)) (orderedFKDyadicHi (N+m) (j m)) := by
  let L (n : ℕ) := orderedFKDyadicLo (N+n) (j n)
  let U (n : ℕ) := orderedFKDyadicHi (N+n) (j n)
  have hl : Monotone L := monotone_nat_of_le_succ fun n=>
    (orderedFKDyadicEndpoints_child (N+n) (j n) (j (n+1)) (H.2.2 n)).1
  have hu : Antitone U := antitone_nat_of_succ_le fun n=>
    (orderedFKDyadicEndpoints_child (N+n) (j n) (j (n+1)) (H.2.2 n)).2
  have hLU (n : ℕ) : L n≤U n :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hUpper (k n : ℕ) : L n≤U k := by
    rcases le_total n k with h|h
    · exact (hl h).trans (hLU k)
    · exact (hLU n).trans (hu h)
  have hB : BddAbove (Set.range L) := ⟨U 0,by rintro _ ⟨n,rfl⟩; exact hUpper 0 n⟩
  exact ⟨le_ciSup hB m,ciSup_le (hUpper m)⟩

theorem orderedFKDyadicBranchTime_tendsto {isDeath : Γ→Bool} {C : OrderedFKDyadicIndex Γ→Bool}
    {a : Γ} {N : ℕ} {j : ℕ→ℕ} (H : OrderedFKDyadicBranch isDeath C a N j) :
    Tendsto (fun m=>orderedFKDyadicLo (N+m) (j m)) atTop (𝓝 (orderedFKDyadicBranchTime N j)) := by
  let L (n : ℕ) := orderedFKDyadicLo (N+n) (j n)
  have hl : Monotone L := monotone_nat_of_le_succ fun n=>
    (orderedFKDyadicEndpoints_child (N+n) (j n) (j (n+1)) (H.2.2 n)).1
  have hB : BddAbove (Set.range L) := ⟨orderedFKDyadicBranchTime N j,by
    rintro _ ⟨m,rfl⟩
    exact (orderedFKDyadicBranchTime_closed H m).1⟩
  exact tendsto_atTop_ciSup hl hB

theorem orderedFKDyadicEndpoint_index (n k m i : ℕ)
    (H : (k:ℝ)/(2:ℝ)^n∈Set.Icc (orderedFKDyadicLo (n+m) i) (orderedFKDyadicHi (n+m) i)) :
    i=k*2^m ∨ i=k*2^m-1 := by
  have hp : 0<(2:ℝ)^(n+m) := by positivity
  have hh : ((k:ℝ)/(2:ℝ)^n)*(2:ℝ)^(n+m)=((k*2^m:ℕ):ℝ) := by
    rw [pow_add]
    push_cast
    field_simp
  have h₁ := (div_le_iff₀ hp).mp H.1
  have h₂ := (le_div_iff₀ hp).mp H.2
  rw [hh] at h₁ h₂
  have ha : i≤k*2^m := by exact_mod_cast h₁
  have hb : k*2^m ≤ i+1 := by exact_mod_cast h₂
  omega

theorem orderedFKDyadicBranchTime_not_dyadic
    {isDeath : Γ→Bool} {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {N : ℕ} {j : ℕ→ℕ}
    (H : OrderedFKDyadicBranch isDeath C a N j)
    (hAvoid : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (n k : ℕ) : orderedFKDyadicBranchTime N j≠(k:ℝ)/(2:ℝ)^n := by
  intro he
  obtain ⟨m,hn,hE⟩ := ((eventually_ge_atTop N).and (hAvoid n k)).exists
  let p := n+m-N
  have hp : N+p=n+m := by dsimp [p]; omega
  have hC := orderedFKDyadicBranchTime_closed H p
  have hO := H.2.1 p
  rw [he,hp] at hC
  rw [hp] at hO
  rcases orderedFKDyadicEndpoint_index n k m (j p) hC with h|h
  · exact hE (Or.inl (h ▸ hO))
  · exact hE (Or.inr (h ▸ hO))

theorem orderedFKDyadicBranchTime_mem {isDeath : Γ→Bool} {C : OrderedFKDyadicIndex Γ→Bool}
    {a : Γ} {N : ℕ} {j : ℕ→ℕ} (H : OrderedFKDyadicBranch isDeath C a N j)
    (hAvoid : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (m : ℕ) : orderedFKDyadicBranchTime N j∈orderedFKDyadicCell (N+m) (j m) := by
  have h := orderedFKDyadicBranchTime_closed H m
  have hne : orderedFKDyadicBranchTime N j≠orderedFKDyadicHi (N+m) (j m) := by
    simpa only [orderedFKDyadicHi,Nat.cast_add,Nat.cast_one] using
      (orderedFKDyadicBranchTime_not_dyadic H hAvoid (N+m) (j m+1))
  exact ⟨h.1,lt_of_le_of_ne h.2 hne⟩

end TFIMCKG
