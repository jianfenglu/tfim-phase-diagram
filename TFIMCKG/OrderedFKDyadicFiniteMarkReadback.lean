module
public import TFIMCKG.OrderedFKDyadicDecodedFiniteness

/-! The exact decoder recovers the native mark-time sets of any finite
physical mark list supported on the original normalized time circle
represented as [0,1). No generic-position or no-dyadic-time premise is
needed for readback, and the count/multiplicity of coincident marks is
not claimed to be encoded. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical Topology

variable {A Γ : Type}

theorem orderedFKDyadicCell_valid_cover {t : ℝ} (ht : t∈Set.Ico 0 1) (n : ℕ) :
    ∃ i : Fin (2^n),t∈orderedFKDyadicCell n i.val := by
  induction n with
  | zero =>
    refine ⟨⟨0,by simp⟩,?_⟩
    simpa [orderedFKDyadicCell] using ht
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    rw [orderedFKDyadicCell_children] at hi
    rcases hi with hi|hi
    · exact ⟨⟨2*i.val,by rw [pow_succ]; have := i.isLt; omega⟩,hi⟩
    · exact ⟨⟨2*i.val+1,by rw [pow_succ]; have := i.isLt; omega⟩,hi⟩

theorem orderedFKDyadicCell_valid_subset (n i : ℕ) (hi : i<2^n) :
    orderedFKDyadicCell n i⊆Set.Ico 0 1 := by
  intro t ht
  refine ⟨(show 0≤(i:ℝ)/(2:ℝ)^n by positivity).trans ht.1,ht.2.trans_le ?_⟩
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).2
  rw [one_mul]
  exact_mod_cast Nat.succ_le_of_lt hi

theorem orderedFKDyadicCell_pair_distance_le (n i : ℕ) {t s : ℝ}
    (ht : t∈orderedFKDyadicCell n i) (hs : s∈orderedFKDyadicCell n i) :
    |t-s|≤((2:ℝ)⁻¹)^n := by
  have ht₁ := ht.1
  have ht₂ := ht.2
  have hs₁ := hs.1
  have hs₂ := hs.2
  have he : (((i:ℝ)+1)/(2:ℝ)^n)-(i:ℝ)/(2:ℝ)^n=((2:ℝ)⁻¹)^n := by
    rw [←sub_div,inv_pow]
    simp
  exact abs_le.mpr ⟨by linarith only [ht₁,ht₂,hs₁,hs₂,he],
    by linarith only [ht₁,ht₂,hs₁,hs₂,he]⟩

/-- These are actual tag-time values of the Poisson list, not cell
traces or intervals. The hypotheses in readback ensure they lie in the
circle chart used by the rest of the construction. -/
def orderedFKFiniteMarkTimes (tag : A→Γ) (w : PoissonIIDMarks (A×ℝ)) (a : Γ) : Set ℝ :=
  {t | ∃ j : Fin w.1,tag (w.2 j).1=a ∧ (w.2 j).2=t}

theorem orderedFKFiniteMarkTimes_finite (tag : A→Γ) (w : PoissonIIDMarks (A×ℝ)) (a : Γ) :
    (orderedFKFiniteMarkTimes tag w a).Finite := by
  apply (Set.finite_range (fun j : Fin w.1=>(w.2 j).2)).subset
  rintro _ ⟨j,_,rfl⟩
  exact ⟨j,rfl⟩

theorem orderedFKDyadicOpenCode_occupied_iff (tag : A→Γ) (isDeath : Γ→Bool)
    (w : PoissonIIDMarks (A×ℝ)) (a : Γ) (n i : ℕ) :
    orderedFKDyadicOpenCode tag isDeath w∈orderedFKCodeOccupied isDeath a n i ↔
      orderedFKMarkOccupies tag w (a,n,i) := by
  by_cases h : orderedFKMarkOccupies tag w (a,n,i) <;> cases hd : isDeath a <;>
    simp [orderedFKCodeOccupied,orderedFKDyadicOpenCode,hd,h]

theorem orderedFKDecodedTimes_finiteMarkReadback (tag : A→Γ) (isDeath : Γ→Bool)
    (w : PoissonIIDMarks (A×ℝ)) (a : Γ)
    (hCircle : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico 0 1) :
    orderedFKDecodedTimes isDeath (orderedFKDyadicOpenCode tag isDeath w) a=
      orderedFKFiniteMarkTimes tag w a := by
  ext t
  constructor
  · intro ht
    have hWitness (n : ℕ) : ∃ j : Fin w.1,tag (w.2 j).1=a ∧
        |(w.2 j).2-t|≤((2:ℝ)⁻¹)^n := by
      obtain ⟨i,hOcc,hTi⟩ := ht n
      obtain ⟨j,hj,hjI⟩ := (orderedFKDyadicOpenCode_occupied_iff tag isDeath w a n i.val).mp hOcc
      exact ⟨j,hj,orderedFKDyadicCell_pair_distance_le n i.val hjI hTi⟩
    let j (n : ℕ) := Classical.choose (hWitness n)
    let f (n : ℕ) := (w.2 (j n)).2
    have hD (n : ℕ) : |f n-t|≤((2:ℝ)⁻¹)^n := (Classical.choose_spec (hWitness n)).2
    have hP : Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hT : Tendsto f atTop (𝓝 t) := by
      apply tendsto_iff_dist_tendsto_zero.2
      apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ hP
      exact Eventually.of_forall fun n=>by simpa only [Real.dist_eq] using hD n
    have hF : IsClosed (orderedFKFiniteMarkTimes tag w a) :=
      (orderedFKFiniteMarkTimes_finite tag w a).isClosed
    apply hF.mem_of_tendsto hT
    apply Eventually.of_forall
    intro n
    exact ⟨j n,(Classical.choose_spec (hWitness n)).1,rfl⟩
  · rintro ⟨j,hj,rfl⟩ n
    obtain ⟨i,hi⟩ := orderedFKDyadicCell_valid_cover (hCircle j) n
    exact ⟨i,(orderedFKDyadicOpenCode_occupied_iff tag isDeath w a n i.val).mpr ⟨j,hj,hi⟩,hi⟩

theorem orderedFKDyadicOpenCode_zeroPad (tag : A→Γ) (isDeath : Γ→Bool)
    (w : PoissonIIDMarks (A×ℝ)) (hCircle : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico 0 1) :
    OrderedFKDyadicZeroPad isDeath (orderedFKDyadicOpenCode tag isDeath w) := by
  intro a n i hi
  have hn : ¬ orderedFKMarkOccupies tag w (a,n,i) := by
    rintro ⟨j,_,hCell⟩
    have hj : (1:ℝ)≤(i:ℝ)/(2:ℝ)^n := by
      apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^n)).2
      rw [one_mul]
      exact_mod_cast hi
    exact (not_lt_of_ge (hj.trans hCell.1)) (hCircle j).2
  cases h : isDeath a <;> simp [orderedFKDyadicOpenCode,h,hn]

end TFIMCKG
