module
public import TFIMCKG.DisorderedSeamTransferReadout
/-! A dimension-free ratio bound for the local ordered positive transfers.
The numerator uses row sums, avoiding any matrix exponential norm
comparison. Every constant closed path pays the diagonal lower bill. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix

variable {B : Type*} [Fintype B] [DecidableEq B]

private theorem disordered_seam_prod_rows (F : List (Matrix B B ℝ)) (q : ℝ) (hq : 0≤q)
    (hpos : ∀ A∈F,∀ i j,0≤A i j) (hrow : ∀ A∈F,∀ i, (∑ j,A i j)≤q) :
    (∀ i j,0≤F.prod i j) ∧ ∀ i,(∑ j,F.prod i j)≤q^F.length := by
  induction F with
  | nil =>
    constructor
    · intro i j
      by_cases h : i=j <;> simp [h]
    · intro i
      simp [Matrix.one_apply]
  | cons A F ih =>
    obtain ⟨hF,hSum⟩ := ih (fun A' h=>hpos A' (List.mem_cons_of_mem _ h))
      (fun A' h=>hrow A' (List.mem_cons_of_mem _ h))
    have hA := hpos A (List.mem_cons_self ..)
    have hARow := hrow A (List.mem_cons_self ..)
    constructor
    · intro i j
      simp only [List.prod_cons,Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _=>mul_nonneg (hA i z) (hF z j))
    · intro i
      simp only [List.prod_cons,List.length_cons,Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
      calc
        _ ≤ ∑ z,A i z*q^F.length := Finset.sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (hSum z) (hA i z))
        _ = (∑ z,A i z)*q^F.length := (Finset.sum_mul _ _ _).symm
        _ ≤ q^(F.length+1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hARow i) (pow_nonneg hq _)

theorem disorderedSeamReadout_trace_lower (M : ℕ) (A : Fin (M+1)→Matrix B B ℂ)
    (a : ℝ) (ha : 0≤a)
    (hEntries : ∀ j i k,∃ u : ℝ,0≤u ∧ A j i k=(u:ℂ))
    (hDiag : ∀ j i,a≤(A j i i).re) :
    (Fintype.card B:ℝ)*a^(M+1)≤(((List.finRange (M+1)).map A).prod).trace.re := by
  classical
  rw [disorderedOrderedProduct_trace,Complex.re_sum]
  have hprod (w : Fin (M+1)→B) :
      (∏ j,A j (w j) (w (j+1))).re = ∏ j,(A j (w j) (w (j+1))).re := by
    have hE (j : Fin (M+1)) :
        ((A j (w j) (w (j+1))).re:ℂ)=A j (w j) (w (j+1)) := by
      obtain ⟨u,_,hu⟩ := hEntries j (w j) (w (j+1))
      simp [hu]
    rw [←show (∏ j,((A j (w j) (w (j+1))).re:ℂ)) =
        (∏ j,A j (w j) (w (j+1))) from Finset.prod_congr rfl (fun j _=>hE j),
      ←Complex.ofReal_prod,Complex.ofReal_re]
  simp_rw [hprod]
  have hN (j i k) : 0≤(A j i k).re := by
    obtain ⟨u,hu,h⟩ := hEntries j i k
    simpa [h] using hu
  let e : B↪(Fin (M+1)→B) := ⟨fun i _=>i,fun i k h=>congrFun h 0⟩
  calc
    _ = ∑ _ : B,a^(M+1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : B,∏ j,(A j (e i j) (e i (j+1))).re := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∏ _ : Fin (M+1),a := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _=>ha) (fun j _=>hDiag j i)
    _ = ∑ w∈Finset.univ.map e,∏ j,(A j (w j) (w (j+1))).re := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _=>Finset.prod_nonneg (fun j _=>hN j _ _))

theorem disorderedSeamReadout_marked_upper (M : ℕ)
    (A : Fin (M+1)→Matrix B B ℝ) (O : Matrix B B ℂ) (q : ℝ) (hq : 0≤q)
    (hEntries : ∀ j i k,0≤A j i k) (hRow : ∀ j i,(∑ k,A j i k)≤q)
    (hObs : ∀ i k,‖O i k‖≤1) :
    ‖(O*((List.finRange (M+1)).map (fun j=>(A j).map Complex.ofReal)).prod).trace‖ ≤
      (Fintype.card B:ℝ)*q^(M+1) := by
  let l := (List.finRange (M+1)).map A
  let X := l.prod
  have hMap :
      ((List.finRange (M+1)).map (fun j=>(A j).map Complex.ofReal)).prod =
        X.map Complex.ofReal := by
    let φ : Matrix B B ℝ→+*Matrix B B ℂ := (Complex.ofRealHom).mapMatrix
    change ((List.finRange (M+1)).map (φ ∘ A)).prod=φ l.prod
    rw [←List.map_map,map_list_prod]
  have hP (F : Matrix B B ℝ) (hF : F∈l) : ∃ j,F=A j := by
    obtain ⟨j,_,h⟩ := List.mem_map.mp hF
    exact ⟨j,h.symm⟩
  have hLen : l.length=M+1 := by simp [l]
  obtain ⟨hNonneg,hSum⟩ := disordered_seam_prod_rows l q hq
    (fun F hF=>by obtain ⟨j,rfl⟩ := hP F hF; exact hEntries j)
    (fun F hF=>by obtain ⟨j,rfl⟩ := hP F hF; exact hRow j)
  rw [hMap]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.map_apply]
  calc
    _ ≤ ∑ i,‖∑ j,O i j*(X j i:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i,∑ j,‖O i j*(X j i:ℂ)‖ := Finset.sum_le_sum (fun i _=>norm_sum_le _ _)
    _ ≤ ∑ i,∑ j,X j i := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hNonneg j i)]
      exact mul_le_of_le_one_left (hNonneg j i) (hObs i j)
    _ = ∑ j,∑ i,X j i := Finset.sum_comm
    _ ≤ (Fintype.card B:ℝ)*q^(M+1) := by
      rw [←hLen]
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hSum j)).trans_eq (by simp [nsmul_eq_mul])

end TFIMCKG
