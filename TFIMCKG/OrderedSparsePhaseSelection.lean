module
public import TFIMCKG.OrderedSparseTiltPhase

/-! Select actual sparse sites from one-site clustering. The two pure
phases use the same sites; no asymptotic independence at prescribed
equal spacings is imported. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators

abbrev orderedAppendColumn {k : ℕ} (P : Fin k → ℕ) (j : ℕ) : Fin (k+1) → ℕ :=
  Fin.lastCases j P

theorem orderedSparseColumnTilt_append {Ω : Type*}
    (z : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (P : Fin k → ℕ) (j : ℕ) (ω : Ω) :
    orderedSparseColumnTilt z t (k+1) (orderedAppendColumn P j) ω =
      orderedSparseColumnTilt z t k P ω * Real.exp (t*z j ω) := by
  unfold orderedSparseColumnTilt
  rw [Fin.sum_univ_castSucc]
  simp only [orderedAppendColumn,Fin.lastCases_castSucc,Fin.lastCases_last,mul_add,Real.exp_add]

theorem orderedAppendColumn_injective {k : ℕ} (P : Fin k → ℕ) (j : ℕ)
    (hP : Function.Injective P) (hj : ∀ i,P i<j) :
    Function.Injective (orderedAppendColumn P j) := by
  intro a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · intro _
      rfl
    · intro h
      simp only [orderedAppendColumn,Fin.lastCases_castSucc,Fin.lastCases_last] at h
      exact ((hj i).ne h.symm).elim
  · intro b
    refine Fin.lastCases ?_ (fun i' => ?_) b
    · intro h
      simp only [orderedAppendColumn,Fin.lastCases_castSucc,Fin.lastCases_last] at h
      exact ((hj i).ne h).elim
    · intro h
      simp only [orderedAppendColumn,Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (hP h)

private theorem orderedSparse_select_for_error
    (A B : (k : ℕ) → (Fin k → ℕ) → ℝ) (a b : ℝ)
    (hA0 : ∀ P,A 0 P=1) (hB0 : ∀ P,B 0 P=1)
    (hA : ∀ k P,Tendsto (fun j => A (k+1) (orderedAppendColumn P j)) atTop (𝓝 (A k P*a)))
    (hB : ∀ k P,Tendsto (fun j => B (k+1) (orderedAppendColumn P j)) atTop (𝓝 (B k P*b)))
    (k N : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ P : Fin k → ℕ, Function.Injective P ∧ (∀ i,N≤P i) ∧
      |A k P-a^k|<ε ∧ |B k P-b^k|<ε := by
  induction k generalizing ε with
  | zero =>
    let P : Fin 0 → ℕ := fun i => Fin.elim0 i
    exact ⟨P,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      by simpa only [hA0,pow_zero,sub_self,abs_zero] using hε,
      by simpa only [hB0,pow_zero,sub_self,abs_zero] using hε⟩
  | succ k ih =>
    let C := max |a| |b| + 1
    have hC : 0<C := by
      have h := (abs_nonneg a).trans (le_max_left |a| |b|)
      unfold C
      linarith
    let δ := (ε/2)/C
    have hδ : 0<δ := div_pos (half_pos hε) hC
    obtain ⟨P,hP,hFloor,hPA,hPB⟩ := ih δ hδ
    have ha : |a|≤C := (le_max_left _ _).trans (by unfold C; linarith)
    have hb : |b|≤C := (le_max_right _ _).trans (by unfold C; linarith)
    have hCalA : |A k P*a-a^(k+1)|<ε/2 := by
      rw [pow_succ,← sub_mul,abs_mul]
      refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_lt ?_
      exact (lt_div_iff₀ hC).mp hPA
    have hCalB : |B k P*b-b^(k+1)|<ε/2 := by
      rw [pow_succ,← sub_mul,abs_mul]
      refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt ?_
      exact (lt_div_iff₀ hC).mp hPB
    have hXA : ∀ᶠ j in atTop, |A (k+1) (orderedAppendColumn P j)-A k P*a|<ε/2 := by
      have hh : Tendsto (fun j => |A (k+1) (orderedAppendColumn P j)-A k P*a|) atTop (𝓝 0) := by
        simpa only [sub_self,abs_zero] using ((hA k P).sub_const (A k P*a)).abs
      exact hh.eventually_lt_const (half_pos hε)
    have hXB : ∀ᶠ j in atTop, |B (k+1) (orderedAppendColumn P j)-B k P*b|<ε/2 := by
      have hh : Tendsto (fun j => |B (k+1) (orderedAppendColumn P j)-B k P*b|) atTop (𝓝 0) := by
        simpa only [sub_self,abs_zero] using ((hB k P).sub_const (B k P*b)).abs
      exact hh.eventually_lt_const (half_pos hε)
    obtain ⟨j,hj,ha',hb'⟩ := ((eventually_ge_atTop (N+1+∑ i,P i)).and (hXA.and hXB)).exists
    have hFar (i : Fin k) : P i<j := by
      have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k))) (f := P)
        (fun i _ => Nat.zero_le (P i)) (Finset.mem_univ i)
      omega
    refine ⟨orderedAppendColumn P j,orderedAppendColumn_injective P j hP hFar,?_,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa only [orderedAppendColumn,Fin.lastCases_last] using (show N≤j by omega)
      · simpa only [orderedAppendColumn,Fin.lastCases_castSucc] using hFloor i'
    · have hh := abs_sub_le (A (k+1) (orderedAppendColumn P j)) (A k P*a) (a^(k+1))
      linarith
    · have hh := abs_sub_le (B (k+1) (orderedAppendColumn P j)) (B k P*b) (b^(k+1))
      linarith

theorem orderedSparse_choose_common_sequence
    (A B : (k : ℕ) → (Fin k → ℕ) → ℝ) (a b : ℝ)
    (hA0 : ∀ P,A 0 P=1) (hB0 : ∀ P,B 0 P=1)
    (hA : ∀ k P,Tendsto (fun j => A (k+1) (orderedAppendColumn P j)) atTop (𝓝 (A k P*a)))
    (hB : ∀ k P,Tendsto (fun j => B (k+1) (orderedAppendColumn P j)) atTop (𝓝 (B k P*b))) :
    ∃ pos : (k : ℕ) → ℕ → Fin k → ℕ,
      (∀ k l,Function.Injective (pos k l) ∧ ∀ i,l≤pos k l i) ∧
      (∀ k,Tendsto (fun l => A k (pos k l)) atTop (𝓝 (a^k))) ∧
      (∀ k,Tendsto (fun l => B k (pos k l)) atTop (𝓝 (b^k))) := by
  have h (k l : ℕ) := orderedSparse_select_for_error A B a b hA0 hB0 hA hB k l
    (1/((l:ℝ)+1)) (by positivity)
  let p (k l : ℕ) := Classical.choose (h k l)
  have hp (k l : ℕ) := Classical.choose_spec (h k l)
  refine ⟨p,fun k l => ⟨(hp k l).1,(hp k l).2.1⟩,?_,?_⟩
  · intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)
    exact ⟨N,fun l hl => by
      rw [Real.dist_eq]
      exact ((hp k l).2.2.1).trans (hN l hl)⟩
  · intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)
    exact ⟨N,fun l hl => by
      rw [Real.dist_eq]
      exact ((hp k l).2.2.2).trans (hN l hl)⟩

end TFIMCKG
