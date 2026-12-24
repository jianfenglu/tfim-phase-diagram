module

public import TFIMCKG.NewResults.Slab.Schedule

/-!
# Lower bounds from prescribed pairs of periodic colors

On different columns use the two constant colors. On one column
each ordered pair of cuts specifies a different first trace. Choose
the second trace constant according to the times in T. The lower bound
therefore sums over all schedules without any multiplicity loss.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M r : ℕ} {b : Boundary} {i j : Site L} {K g q : ℝ}
    {u : Fin (M+1) → ℝ} {T : Finset (Fin (M+1))}

def slabPaintedSum (i j : Site L) (J : FKTrotterEdge L M b → ℝ) (T : Finset (Fin (M+1)))
    (q : ℝ) (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M) :=
  ∑ p, slabTraceMass q p * slabLocalSum i j J T (slabPaint i j c p) h a z

theorem slabPaintedSum_swap (hij : i ≠ j) (J : FKTrotterEdge L M b → ℝ)
    (T : Finset (Fin (M+1))) (q : ℝ) (c : SpinConfig (FKTrotterVertex L M)) (h : Bool)
    (a z : FKTrotterVertex L M) :
    slabPaintedSum j i J T q c h a z = slabPaintedSum i j J T q c h a z := by
  have he : slabExterior (M := M) j i = slabExterior i j :=
    Set.ext fun _ => and_comm
  symm
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  simp only [Equiv.prodComm_apply, slabPaint_swap hij, slabTraceMass,
    Prod.fst_swap, Prod.snd_swap, slabLocalSum, he]
  rw [mul_comm (q ^ (slabJumps p.1).card)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => add_comm _ _)

theorem slabJumps_const (M : ℕ) (h : Bool) :
    slabJumps (fun _ : Fin (M+1) => h) = ∅ := by
  ext t
  simp

theorem slabJumps_arc (h : Bool) {t w : Fin (M+1)} (ht : t ≠ w) :
    slabJumps (slabArcColor h t w) = {t,w} := by
  ext k
  rw [mem_slabJumps,Finset.mem_insert,Finset.mem_singleton,← slabArc_jump_iff ht]
  by_cases h₁ : k ∈ slabArc t w <;> by_cases h₂ : k + 1 ∈ slabArc t w <;>
    simp [slabArcColor,h₁,h₂]

private theorem slabArcColor_injective (h : Bool) {a z : Fin (M+1)}
    {x y : ↥(slabArcPairs r a z)}
    (he : slabArcColor h x.val.1 x.val.2 = slabArcColor h y.val.1 y.val.2) :
    x = y := by
  apply Subtype.ext
  refine slabArc_injOn (ne_of_mem_slabArcPairs x.property)
    (ne_of_mem_slabArcPairs y.property) ?_
  ext k
  have hk := congrFun he k
  by_cases hx : k ∈ slabArc x.val.1 x.val.2 <;>
    by_cases hy : k ∈ slabArc y.val.1 y.val.2 <;> simp_all [slabArcColor]

theorem slabPaintedSum_same (e : ↥(bonds L b)) (he : SlabEnds e i j) (hij : i ≠ j)
    (hM : M+1 = 8*r) (hr : 0 < r) (hg : 0 < g) (hK : 0 < K)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (hT : 4*r ≤ T.card) (hq : 0 < q)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : Fin (M+1)) :
    (r:ℝ) * slabDist a z * (q^2 * (r * (Real.exp (-2*g) * slabBridgeFloor K g))) ≤
      slabPaintedSum i j (slabCycleCoupling (b := b) g u) T q c h (i,a) (i,z) := by
  let I := ↥(slabArcPairs r a z)
  let J := slabCycleCoupling (b := b) (L := L) g u
  let A := (r:ℝ) * (Real.exp (-2*g) * slabBridgeFloor K g)
  have hA : 0 < A := by have := slabBridgeFloor_pos hK g; unfold A; positivity
  have hJ (e) : 0 ≤ J e := slabCycleCoupling_nonneg hg (fun t => (half_pos hK).le.trans (hu t).1) e
  let F (p : SlabTraces M) := slabTraceMass q p *
    slabLocalSum i j J T (slabPaint i j c p) h (i,a) (i,z)
  have hf (p) : 0 ≤ F p := mul_nonneg (slabTraceMass_pos hq p).le
    (slabLocalSum_nonneg i j hJ T _ _ _ _)
  have hpair (x : I) : ∃ h' : Bool, A ≤
      slabLocalSum i j J T (slabPaint i j c (slabArcColor h x.val.1 x.val.2, fun _ => h'))
        h (i,a) (i,z) :=
    exists_slabLocalSum_ge_of_mem_slabArcPairs e he hij hM hr hg hK hu hT c h x.property
  choose k hk using hpair
  let f : I ↪ SlabTraces M :=
    ⟨fun x => (slabArcColor h x.val.1 x.val.2, fun _ => k x),
      fun _ _ hx => slabArcColor_injective h (congrArg Prod.fst hx)⟩
  have hc : (r:ℝ) * (slabDist a z : ℝ) ≤ Fintype.card I := by
    rw [show Fintype.card I = (slabArcPairs r a z).card from Fintype.card_coe _]
    exact_mod_cast mul_slabDist_le_card_slabArcPairs hM a z
  calc
    _ ≤ Fintype.card I * (q^2 * A) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _x : I, q^2 * A := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ∑ x : I, F (f x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have ht := ne_of_mem_slabArcPairs x.property
      have hw : slabTraceMass q (f x) = q^2 := by
        change q ^ (slabJumps (slabArcColor h x.val.1 x.val.2)).card *
          q ^ (slabJumps (fun _ : Fin (M+1) => k x)).card = _
        rw [slabJumps_arc h ht, Finset.card_pair ht, slabJumps_const,
          Finset.card_empty,pow_zero,mul_one]
      rw [show F (f x) = slabTraceMass q (f x) * _ from rfl, hw]
      exact mul_le_mul_of_nonneg_left (hk x) (sq_nonneg q)
    _ ≤ ∑ p, F p := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hf p)

theorem slabPaintedSum_different (hij : i ≠ j) (b : Boundary)
    (hM : M+1 = 8*r) (hg : 0 < g) (hK : 0 < K)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (hT : 4*r ≤ T.card) (hq : 0 < q)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : Fin (M+1)) :
    (↑(M+1 : ℕ) : ℝ) * (Real.exp (-2*g)^2 / 2) ≤
      slabPaintedSum i j (slabCycleCoupling (b := b) g u) T q c h (i,a) (j,z) := by
  let J := slabCycleCoupling (b := b) (L := L) g u
  let A := (slabExterior (M := M) i j)ᶜ
  let I := simonInsideWeight fkTrotterSrc fkTrotterDst A J
  let p : SlabTraces M := (fun _ => h, fun _ => !h)
  let C := slabPaint i j c p
  have hJ (e) : 0 ≤ J e := slabCycleCoupling_nonneg hg (fun t => (half_pos hK).le.trans (hu t).1) e
  have hI := simonInsideWeight_nonneg fkTrotterSrc fkTrotterDst A hJ
  have ht (x : Site L) (hx : x = i ∨ x = j) (k : Fin (M+1)) :
      trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) ≤ I (.inr (x,k)) := by
    have ha (t : Fin (M+1)) : (x,t) ∈ A := fun hn => hx.elim hn.1 hn.2
    unfold I
    rw [simonInsideWeight,fkTrotterSrc,fkTrotterDst,ite_eq_left ⟨ha k,ha (k+1)⟩]
    exact le_rfl
  have hl := exp_neg_two_mul_le_replicaPair_of_const_column i hg hI (ht i (.inl rfl))
    C h (fun k => slabPaint_left i j c p k) a
  have hr := exp_neg_two_mul_le_replicaPair_of_const_column j hg hI (ht j (.inr rfl))
    C (!h) (fun k => slabPaint_right hij c p k) z
  have hw : slabTraceMass q p = 1 := by
    simp only [p,slabTraceMass,slabJumps_const,Finset.card_empty,pow_zero,one_mul]
  have hc : (↑(M+1 : ℕ) : ℝ) ≤ 2 * T.card := by
    exact_mod_cast (show M+1 ≤ 2*T.card by omega)
  calc
    _ ≤ T.card * Real.exp (-2*g)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.exp (-2*g)))]
    _ = ∑ _ ∈ T, Real.exp (-2*g)^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ slabTraceMass q p * slabLocalSum i j J T C h (i,a) (j,z) := by
      rw [hw,one_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [sq]
      refine (mul_le_mul (hl k) (hr k) (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans (hl k))).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg (replicaPair_mem_unit _ _ hI C h _ _).1
        (replicaPair_mem_unit _ _ hI C (!h) _ _).1)
    _ ≤ _ := Finset.single_le_sum (f := fun t => slabTraceMass q t *
        slabLocalSum i j J T (slabPaint i j c t) h (i,a) (j,z))
      (fun t _ => mul_nonneg (slabTraceMass_pos hq t).le
        (slabLocalSum_nonneg i j hJ T _ _ _ _)) (Finset.mem_univ p)

end TFIMCKG
