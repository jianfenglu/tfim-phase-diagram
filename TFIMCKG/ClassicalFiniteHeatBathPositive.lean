module
public import TFIMCKG.ClassicalGrossHeatBathNormalization
public import TFIMCKG.ClassicalCriticalIntercept

/-! A fixed-volume certificate on the exact simple graph, useful only
to handle a finite exceptional side length when importing a classical
asymptotic result. It is not a volume-uniform argument. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

private theorem classical_hypercube_pairwise_spread {L : ℕ}
    (f : ClassicalConfiguration L→ℝ) (d : ℝ) (hd : 0≤d)
    (hEdge : ∀ x s,(f (flip x s)-f s)^2≤d) (s t : ClassicalConfiguration L) :
    (f t-f s)^2≤d*(4:ℝ)^Fintype.card (Site L) := by
  let c (T : Finset (Site L)) (x : Site L) := if x∈T then t x else s x
  have h (T : Finset (Site L)) : (f (c T)-f s)^2≤d*(4:ℝ)^T.card := by
    induction T using Finset.induction_on with
    | empty => simpa [c] using hd
    | @insert x T hx ih =>
      have he : (f (c (insert x T))-f (c T))^2≤d := by
        by_cases hsame : t x=s x
        · have hC : c (insert x T)=c T := by
            funext y
            by_cases hy : y=x
            · subst y; simp [c,hx,hsame]
            · simp [c,hy]
          simpa [hC] using hd
        · have hnot : t x= !(s x) := by
            cases ht : t x <;> cases hs : s x <;> simp_all
          have hC : c (insert x T)=flip x (c T) := by
            funext y
            by_cases hy : y=x
            · subst y
              simpa [c,hx] using hnot
            · simp [c,hy,flip_apply_ne hy]
          simpa [hC] using hEdge x (c T)
      rw [Finset.card_insert_of_notMem hx,pow_succ (4:ℝ) T.card]
      have hp : 1≤(4:ℝ)^T.card := one_le_pow₀ (by norm_num)
      have hp' := mul_le_mul_of_nonneg_left hp hd
      nlinarith only [he,ih,hp',sq_nonneg ((f (c (insert x T))-f (c T))-
        (f (c T)-f s))]
  simpa [c] using h Finset.univ

theorem classical_finite_heatBath_positive_Poincare (L : ℕ) (b : Boundary) (K : ℝ) :
    ∃ lam : ℝ,0<lam ∧ HasClassicalHeatBathPoincare (L:=L) b K lam := by
  let π := classicalGibbsProb (L:=L) b K
  let r := classicalHBRate (L:=L) b K
  let m := classicalHeatBathRateFloor K
  let B := (Real.log 2+8*|K|)*(L:ℝ)^2
  let p := Real.exp (-B)
  have hp : 0<p := Real.exp_pos _
  have hm : 0<m := classicalHeatBathRateFloor_pos K
  have hpw (s : ClassicalConfiguration L) : p≤π s := by
    have hh := classical_log_mass_volume_upper L b K s
    exact (Real.exp_le_exp.mpr (show -B≤Real.log (π s) by dsimp [B,π]; linarith only [hh])).trans_eq
      (Real.exp_log (classicalGibbsProb_pos b K s))
  have hπ : ∑ s,π s=1 := sum_classicalGibbsProb L b K
  let D := (4:ℝ)^Fintype.card (Site L)
  have hD : 0<D := by unfold D; positivity
  let lam := p*m/(2*D)
  have hlam : 0<lam := by unfold lam; positivity
  refine ⟨lam,hlam,?_⟩
  intro f hf
  let E := classicalDirichlet π r f
  let M := ∑ s,π s*f s^2
  have hterm (x : Site L) (s : ClassicalConfiguration L) :
      0≤π s*r x s*(f (flip x s)-f s)^2 :=
    mul_nonneg (mul_nonneg (classicalGibbsProb_pos b K s).le (classicalHeatBathFlipRate_pos _).le)
      (sq_nonneg _)
  have hE : 0≤E := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun s _=>hterm x s)
  let d := (2*E)/(p*m)
  have hd : 0≤d := by unfold d; positivity
  have he (x : Site L) (s : ClassicalConfiguration L) : (f (flip x s)-f s)^2≤d := by
    have hlocal := Finset.single_le_sum (s:=Finset.univ) (f:=fun a=>π a*r x a*(f (flip x a)-f a)^2)
      (fun a _=>hterm x a) (Finset.mem_univ s)
    have hglobal := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun y=>∑ a,π a*r y a*(f (flip y a)-f a)^2)
      (fun y _=>Finset.sum_nonneg fun a _=>hterm y a) (Finset.mem_univ x)
    have hweight : p*m≤π s*r x s :=
      mul_le_mul (hpw s) (classicalHeatBathRateFloor_le b K x s) hm.le (classicalGibbsProb_pos b K s).le
    apply (le_div_iff₀ (mul_pos hp hm)).mpr
    calc
      _ ≤ π s*r x s*(f (flip x s)-f s)^2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
      _ ≤ ∑ y,∑ a,π a*r y a*(f (flip y a)-f a)^2 := hlocal.trans hglobal
      _ = 2*E := by unfold E classicalDirichlet; ring
  have hpair (s t : ClassicalConfiguration L) : (f t-f s)^2≤d*D :=
    classical_hypercube_pairwise_spread f d hd he s t
  have hf' : ∑ s,π s*f s=0 := hf
  let T (s : ClassicalConfiguration L) := ∑ t,π t*(f t-f s)^2
  have hT (s : ClassicalConfiguration L) : T s=M+(f s)^2 := by
    unfold T M
    calc
      _ = ∑ t,(π t*f t^2-(π t*f t)*(2*f s)+π t*(f s)^2) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,hf',hπ];ring
  have hT' (s : ClassicalConfiguration L) : T s≤d*D := by
    calc
      _ ≤ ∑ t,π t*(d*D) := Finset.sum_le_sum fun t _=>
        mul_le_mul_of_nonneg_left (hpair s t) (classicalGibbsProb_pos b K t).le
      _ = _ := by rw [←Finset.sum_mul,hπ,one_mul]
  let s₀ : ClassicalConfiguration L := fun _=>false
  have hM : M≤d*D := by linarith only [hT s₀,hT' s₀,sq_nonneg (f s₀)]
  change lam*M≤E
  apply (div_mul_eq_mul_div (p*m) (2*D) M).trans_le
  apply (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr
  have h := mul_le_mul_of_nonneg_left hM (mul_pos hp hm).le
  calc
    _ ≤ (p*m)*(d*D) := h
    _ = _ := by unfold d; field_simp [hp.ne',hm.ne'] <;> ring

/-- Guarantees a positive entropy rate on the exact tiny graph without a
large-torus convention or a hidden classical import. The estimate is not
asserted uniform as L grows. -/
theorem classical_finite_heatBath_positive_MLSI (L : ℕ) (b : Boundary) (K : ℝ) :
    ∃ α : ℝ,0<α ∧ HasClassicalHeatBathMLSI (L:=L) b K α := by
  obtain ⟨lam,hlam,hP⟩ := classical_finite_heatBath_positive_Poincare L b K
  let B := (Real.log 2+8*|K|)*(L:ℝ)^2
  have hB : 0≤B := by unfold B; exact mul_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (sq_nonneg _)
  refine ⟨lam/(2*(5+4*B)),div_pos hlam (by positivity),?_⟩
  exact classical_heatBath_Poincare_to_MLSI b K lam B hlam.le hB (classical_log_mass_volume_upper L b K) hP

end TFIMCKG
