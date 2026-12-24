module
public import TFIMCKG.DisorderedResamplingGenProbability
public import Mathlib.Algebra.Order.Floor.Semiring
/-! Stopped-generation events on the actual finite k-root forest:
late nonempty stop implies half-time survival, and persistent large
population through the second half implies the quadratic total bill. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {b d k : ℕ}

def disorderedGWSmallLateEvent (ε : ℝ) (w : DisorderedGWForest b d k) : Prop :=
  ∃ j, (d+1)/2≤j ∧ j≤d ∧
    0<disorderedGWForestGeneration b d k j w ∧ (disorderedGWForestGeneration b d k j w:ℝ)≤ε*d

def disorderedGWLargeLateEvent (ε : ℝ) (w : DisorderedGWForest b d k) : Prop :=
  ∀ j, (d+1)/2≤j → j≤d → ε*d<(disorderedGWForestGeneration b d k j w:ℝ)

theorem disorderedGWSmallLate_mass (ε p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    (∑ w∈Finset.univ.filter (disorderedGWSmallLateEvent (b:=b) (d:=d) (k:=k) ε),
      disorderedGWForestWeight b d k p w) ≤ (k:ℝ)*(p*(b:ℝ))^(d/2) := by
  apply le_trans _ (disorderedGWForestGeneration_survival b d k (d/2) (by omega) p hp hp1)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨j,hj,_,hpos,_⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      disorderedGWForestGeneration_survival_backwards b d k (d/2) j (by omega) w hpos⟩
  · exact fun w _ _=>disorderedGWForestWeight_nonneg b d k p hp hp1 w

theorem disorderedGWLargeLate_total (ε : ℝ) (hε : 0≤ε) (w : DisorderedGWForest b d k)
    (h : disorderedGWLargeLateEvent ε w) :
    ⌈ε*(d:ℝ)*((d/2:ℕ):ℝ)⌉₊ ≤ disorderedGWForestTotal b d k w := by
  apply Nat.ceil_le.2
  let s := Finset.univ.filter (fun j : Fin (d+1)=>(d+1)/2≤j.val)
  have hs : d/2≤s.card := by
    let u : Fin (d/2) ↪ Fin (d+1) :=
      ⟨fun j=>⟨(d+1)/2+j.val,by have := j.isLt; omega⟩,fun i j h=>Fin.ext (by
         have hh := congrArg Fin.val h
         change (d+1)/2+i.val=(d+1)/2+j.val at hh
         omega)⟩
    have hSub : (Finset.univ.map u) ⊆ s := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
    have hh := Finset.card_le_card hSub
    simpa using hh
  have hs' : ((d/2:ℕ):ℝ)≤s.card := by exact_mod_cast hs
  calc
    _ ≤ ε*(d:ℝ)*(s.card:ℝ) := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = ∑ j∈s, ε*(d:ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ j∈s, (disorderedGWForestGeneration b d k j.val w:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (h j.val (Finset.mem_filter.mp hj).2 (Nat.le_of_lt_succ j.isLt)).le
    _ ≤ ∑ j : Fin (d+1), (disorderedGWForestGeneration b d k j.val w:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
    _ = _ := by exact_mod_cast disorderedGWForestGeneration_sum b d k w

theorem disorderedGWLargeLate_mass (ε p z v : ℝ) (hε : 0≤ε)
    (hp : 0≤p) (hp1 : p≤1) (hz : 1≤z) (hzv : z≤v) (hGate : z*((1-p)+p*v^b)≤v) :
    (∑ w∈Finset.univ.filter (disorderedGWLargeLateEvent (b:=b) (d:=d) (k:=k) ε),
      disorderedGWForestWeight b d k p w) ≤
      v^k/z^⌈ε*(d:ℝ)*((d/2:ℕ):ℝ)⌉₊ := by
  apply le_trans _ (disorderedGWForestTotal_tail b d k _ p z v hp hp1 hz hzv hGate)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,disorderedGWLargeLate_total ε hε w (Finset.mem_filter.mp hw).2⟩
  · exact fun w _ _=>disorderedGWForestWeight_nonneg b d k p hp hp1 w

end TFIMCKG
