module

public import TFIMCKG.NewResults.Queries.Spatial
public import TFIMCKG.NewResults.Queries.Wall

/-!
# Shielding by the pinned shell

Appendix L.2.5, pp. 159–160, L5849. In two copies exchange the rods
strictly inside the shell, keeping each copy's exterior profile in place.
The fixed shell separates the bonds of the two regions. The resulting
identity of unnormalized weights also applies to inadmissible samples.
-/

public section
namespace TFIMCKG

/-- Pair a sample in the specified center slice with an unrestricted sample.
The two copies have common pins. The first copy keeps the region containing
the center and receives the second copy's surroundings, and conversely. -/
private theorem querySlice_mul_queryMass_of_exchange
    {E B I X Y : Type*} [DecidableEq I] [Fintype I] [Fintype Y]
    (μ : QueryState E B I X Y → ℝ) {Q R : Finset I} {i : I} (hi : i ∉ Q) (hiR : i ∈ R)
    (z z' : QueryState E B I X Y) (hp : z.2.2 = z'.2.2)
    (hex : ∀ x y : I → Y, (∀ j ∈ Q, x j = y j) →
      μ (z.1, z.2.1, x) * μ (z'.1, z'.2.1, y) =
        μ (z'.1, z'.2.1, R.piecewise x y) * μ (z.1, z.2.1, R.piecewise y x)) (u : Y) :
    querySlice μ Q i z u * queryMass μ Q z' = querySlice μ Q i z' u * queryMass μ Q z := by
  classical
  let F := fun p : (I → Y) × (I → Y) => (R.piecewise p.1 p.2, R.piecewise p.2 p.1)
  have hinv (p) : F (F p) = p := by
    simp only [F, Finset.piecewise_idem_left, Finset.piecewise_idem_right,
      Finset.piecewise_same]
  let pins := fun x : I → Y => ∀ j ∈ Q, x j = z'.2.2 j
  let D := ((Finset.univ.filter fun x : I → Y => x i = u).filter pins) ×ˢ
    (Finset.univ.filter pins)
  have hpin (x y) (hx : pins x) (hy : pins y) : pins (R.piecewise x y) := by
    intro j hj
    by_cases h : j ∈ R
    · rw [Finset.piecewise_eq_of_mem _ _ _ h, hx j hj]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h, hy j hj]
  have hmap (p) (h : p ∈ D) : F p ∈ D := by
    simp only [D, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨⟨(Finset.piecewise_eq_of_mem R _ _ hiR).trans h.1.1, hpin _ _ h.1.2 h.2⟩,
      hpin _ _ h.2 h.1.2⟩
  simp only [querySlice_eq_sum μ hi, queryMass_eq_sum, hp, ← Finset.sum_filter,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' F F hmap hmap (fun p _ => hinv p) (fun p _ => hinv p) ?_
  intro p h
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact hex p.1 p.2 fun j hj => (h.1.2 j hj).trans (h.2 j hj).symm

variable {L m N t : ℕ} {S B : Finset (Site L)}

/-- A bond that meets the strict interior lies entirely in the closed ball.
All other bonds lie on or beyond the shell, so their two contributions switch. -/
private theorem meshRodAction_add_exchange (b : Boundary) (K h : ℝ) (i : Site L)
    (x y x' y' : Site L → MeshRod m N)
    (hin : ∀ j, rodBoxDistance b i j ≤ t → x j = x' j ∧ y j = y' j)
    (hout : ∀ j, t ≤ rodBoxDistance b i j → x j = y' j ∧ y j = x' j) :
    meshRodAction b S K h x + meshRodAction b S K h y =
      meshRodAction b S K h x' + meshRodAction b S K h y' := by
  simp only [meshRodAction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hb : e ∈ bonds L b := (Finset.mem_filter.mp he).1
  have hprod (a a' : Site L → MeshRod m N) (ha : ∀ v ∈ e, a v = a' v) :
      h * K * ∏ v ∈ e, spin (a v j k.succ) = h * K * ∏ v ∈ e, spin (a' v j k.succ) := by
    refine congrArg (h * K * ·) (Finset.prod_congr rfl fun v hv => ?_)
    rw [ha v hv]
  by_cases hi : ∃ v ∈ e, rodBoxDistance b i v < t
  · obtain ⟨v, hv, hvd⟩ := hi
    have hnear (w) (hw : w ∈ e) := hin w ((rodBoxDistance_edge b i hb hv hw).trans hvd)
    exact congrArg₂ (· + ·) (hprod x x' fun w hw => (hnear w hw).1)
      (hprod y y' fun w hw => (hnear w hw).2)
  · have hfar (w) (hw : w ∈ e) := hout w (le_of_not_gt fun h => hi ⟨w, hw, h⟩)
    refine Eq.trans ?_ (add_comm _ _)
    exact congrArg₂ (· + ·) (hprod x y' fun w hw => (hfar w hw).1)
      (hprod y x' fun w hw => (hfar w hw).2)

private theorem meshRodAt_exchange (b : Boundary) (i : Site L) {R : Finset ↥S}
    (hR : ∀ j : ↥S, j ∈ R ↔ rodBoxDistance b i j.val < t)
    (β γ : ↥B → MeshRod m N) (x y : ↥S → MeshRod m N)
    (hc : ∀ j ∈ queryContacts b t B i, β j = γ j)
    (hs : ∀ j : ↥S, rodBoxDistance b i j.val = t → x j = y j) (v : Site L) :
    (rodBoxDistance b i v ≤ t → meshRodAt S B β x v =
      meshRodAt S B γ (R.piecewise x y) v) ∧
    (t ≤ rodBoxDistance b i v → meshRodAt S B γ y v =
      meshRodAt S B γ (R.piecewise x y) v) := by
  unfold meshRodAt
  by_cases hv : v ∈ S
  · simp only [dite_eq_left hv]
    by_cases h : rodBoxDistance b i v < t
    · rw [Finset.piecewise_eq_of_mem _ _ _ ((hR ⟨v, hv⟩).mpr h)]
      exact ⟨fun _ => rfl, fun h' => (h.not_ge h').elim⟩
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (mt (hR ⟨v, hv⟩).mp h)]
      exact ⟨fun h' => hs ⟨v, hv⟩ (le_antisymm h' (le_of_not_gt h)), fun _ => rfl⟩
  simp only [dite_eq_right hv, implies_true, and_true]
  intro h
  by_cases hv' : v ∈ B
  · rw [dite_eq_left hv', dite_eq_left hv']
    exact hc ⟨v, hv'⟩ (mem_queryContacts.mpr h)
  · rw [dite_eq_right hv', dite_eq_right hv']

private theorem meshQueryWeight_exchange (b : Boundary) (K g h : ℝ) (i : Site L)
    {R : Finset ↥S} (hR : ∀ j : ↥S, j ∈ R ↔ rodBoxDistance b i j.val < t)
    (p : MeshEndpoints L) (β γ : ↥B → MeshRod m N) (x y : ↥S → MeshRod m N)
    (hc : ∀ j ∈ queryContacts b t B i, β j = γ j)
    (hs : ∀ j : ↥S, rodBoxDistance b i j.val = t → x j = y j) :
    meshQueryWeight b K g h S B (p, β, x) * meshQueryWeight b K g h S B (p, γ, y) =
      meshQueryWeight b K g h S B (p, γ, R.piecewise x y) *
        meshQueryWeight b K g h S B (p, β, R.piecewise y x) := by
  simp only [meshQueryWeight_product]
  rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ R
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj, Finset.piecewise_eq_of_mem _ _ _ hj]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj, Finset.piecewise_eq_of_notMem _ _ _ hj,
        mul_comm]
  · have hxy := meshRodAt_exchange b i hR β γ x y hc hs
    have hyx := meshRodAt_exchange b i hR γ β y x (fun j hj => (hc j hj).symm)
      (fun j hj => (hs j hj).symm)
    rw [← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (meshRodAction_add_exchange (t := t) b K h i _ _ _ _
      (fun v hv => ⟨(hxy v).1 hv, (hyx v).1 hv⟩)
      (fun v hv => ⟨(hyx v).2 hv, (hxy v).2 hv⟩))

/-- With all previously prescribed rods and remaining shell rods pinned,
the center marginal only reads exterior profiles up to distance `t`.
Impossible pins give the zero law for both profiles. -/
theorem meshShield (b : Boundary) (K g h : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (S B : Finset (Site L)) (t : ℕ) (ht : 1 ≤ t) :
    MeshShield b K g h S B m N t := by
  unfold MeshShield
  intro μ P i hi z z' he hp hc Q
  have hpos : 0 < queryMass μ Q z ↔ 0 < queryMass μ Q z' := by
    simp only [μ, meshQueryMass_pos_iff b K g h hg hh hm hN, he, hp]
  funext u
  rcases (queryMass_nonneg (meshQueryWeight_nonneg b K g h hg hh S B) Q z).eq_or_lt with hz | hz
  · have hz' : queryMass μ Q z' = 0 :=
      le_antisymm (le_of_not_gt (mt hpos.mpr (not_lt_of_ge hz.ge)))
        (queryMass_nonneg (meshQueryWeight_nonneg b K g h hg hh S B) Q z')
    rw [queryMarginal_of_mass_eq_zero hz.symm, queryMarginal_of_mass_eq_zero hz']
  have hiQ : i ∉ Q := by
    simp only [Q, Finset.mem_union, hi, self_notMem_queryChildren b ht, or_self, not_false_eq_true]
  rw [queryMarginal_eq_div μ hiQ, queryMarginal_eq_div μ hiQ,
    div_eq_div_iff hz.ne' (hpos.mp hz).ne']
  let R := S.attach.filter fun j => rodBoxDistance b i.val j.val < t
  have hR (j : ↥S) : j ∈ R ↔ rodBoxDistance b i.val j.val < t := by
    simp only [R, Finset.mem_filter, Finset.mem_attach, true_and]
  have hiR : i ∈ R := (hR i).mpr (by rw [rodBoxDistance_self]; exact ht)
  refine querySlice_mul_queryMass_of_exchange μ hiQ hiR z z' hp ?_ u
  intro x y hxy
  rw [he]
  refine meshQueryWeight_exchange b K g h i.val hR z'.1 z.2.1 z'.2.1 x y hc ?_
  intro j hj
  apply hxy
  by_cases hjP : j ∈ P
  · exact Finset.mem_union_left _ hjP
  · exact Finset.mem_union_right _ (mem_queryChildren.mpr ⟨hjP, hj⟩)

end TFIMCKG
