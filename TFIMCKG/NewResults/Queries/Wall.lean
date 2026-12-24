module

public import TFIMCKG.NewResults.Queries.Pins
public import TFIMCKG.NewResults.Queries.Fiber
public import TFIMCKG.NewResults.Queries.FlipAverage
public import TFIMCKG.NewResults.Queries.Shrink

/-!
# One four-corner bound for both positive estimates

We compare unnormalized fibers at two prescribed center histories. They
may even have different output bits at the center. Summing over the second
history compares the normalized center laws. Summing over both compares
terminal flip ratios without revealing successive neighboring rods.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N t : ℕ} {S B : Finset (Site L)} {b : Boundary} {K g h δ : ℝ}

def meshRow (z : MeshQuery S B m N) (y : SpinConfig (Site L)) : MeshQuery S B m N :=
  ((y,z.1.2),z.2)

/-- Changing pins or exterior data on the sphere of radius t. The numerator
row y may differ at the center only. Zero fibers are allowed. -/
def MeshWallComparison (b : Boundary) (K g h : ℝ) (S B : Finset (Site L))
    (m N t : ℕ) (δ : ℝ) : Prop :=
  let μ := meshQueryWeight b K g h S B (m := m) (N := N)
  ∀ (i : ↥S) (P : Finset ↥S), i ∉ P →
  ∀ z z' : MeshQuery S B m N, z.1 = z'.1 →
    (∀ j ∈ P, rodBoxDistance b i.val j.val ≠ t → z.2.2 j = z'.2.2 j) →
    (∀ j : ↥B, rodBoxDistance b i.val j.val ≠ t → z.2.1 j = z'.2.1 j) →
  ∀ y, (∀ j, j ≠ i.val → y j = z.1.1 j) →
  ∀ u v, querySlice μ P i (meshRow z y) u * querySlice μ P i z' v ≤
    (1+δ) * (querySlice μ P i (meshRow z' y) u * querySlice μ P i z v)

/-- Once the free shell is pinned, more distant boundary data cannot
affect the center marginal. -/
def MeshShield (b : Boundary) (K g h : ℝ) (S B : Finset (Site L)) (m N t : ℕ) : Prop :=
  let μ := meshQueryWeight b K g h S B (m := m) (N := N)
  ∀ (P : Finset ↥S) (i : ↥S), i ∉ P →
  ∀ z z' : MeshQuery S B m N, z.1 = z'.1 → z.2.2 = z'.2.2 →
    (∀ j ∈ queryContacts b t B i.val, z.2.1 j = z'.2.1 j) →
    let Q := P ∪ queryChildren b t S P i
    queryMarginal μ Q i z = queryMarginal μ Q i z'

theorem MeshWallComparison.minorize (hw : MeshWallComparison b K g h S B m N t δ)
    (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (ht : 1 ≤ t) (hδ : δ ≤ 1) (hs : MeshShield b K g h S B m N t) :
    QueryShellControl b S B t δ (meshQueryWeight b K g h S B (m := m) (N := N)) := by
  intro P i hi
  let D := queryChildren b t S P i
  let Q := P ∪ D
  let μ := meshQueryWeight b K g h S B (m := m) (N := N)
  have hiQ : i ∉ Q := by simp only [Q, D, Finset.mem_union, hi, self_notMem_queryChildren b ht,
    or_self, not_false_eq_true]
  refine ⟨meshFilling S hm hN, hs P i hi, ?_⟩
  intro z hz
  let z' := queryPut D z (meshFilling S hm hN z.1)
  have hz' : 0 < queryMass μ Q z' := meshQueryMass_union_put_filling_pos b K g h hg hh hm hN P D z hz
  refine ⟨hz',fun u => ?_⟩
  have hp : ∀ j ∈ Q, rodBoxDistance b i.val j.val ≠ t → z'.2.2 j = z.2.2 j := by
    intro j _ hj
    have hD : j ∉ D := fun hmem => hj (mem_queryChildren.mp hmem).2
    exact Finset.piecewise_eq_of_notMem _ _ _ hD
  have hcross := hw i Q hiQ z' z rfl hp (fun _ _ => rfl) z.1.1 (fun _ _ => rfl)
  have hu := queryMarginal_le_of_cross hiQ hz' hz (a := 1+δ) hcross u
  have hnn := queryMarginal_nonneg (meshQueryWeight_nonneg b K g h hg hh S B) Q i z u
  refine (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hδ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hnn (by nlinarith [sq_nonneg δ])

theorem MeshWallComparison.mass (hw : MeshWallComparison b K g h S B m N t δ)
    (i : ↥S) (hd : ∀ j : ↥B, rodBoxDistance b i.val j.val = t)
    (z z' : MeshQuery S B m N) (he : z.1 = z'.1)
    (y : SpinConfig (Site L)) (hy : ∀ j, j ≠ i.val → y j = z.1.1 j) :
    let μ := meshQueryWeight b K g h S B (m := m) (N := N)
    queryMass μ ∅ (meshRow z y) * queryMass μ ∅ z' ≤
      (1+δ) * (queryMass μ ∅ (meshRow z' y) * queryMass μ ∅ z) := by
  intro μ
  have hi : i ∉ (∅ : Finset ↥S) := Finset.notMem_empty _
  have h := hw i ∅ hi z z' he (by simp) (fun j hj => (hj (hd j)).elim) y hy
  have hh := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => h u v
  simpa only [← Finset.mul_sum, ← Finset.sum_mul, sum_querySlice _ hi] using hh

theorem meshConditionalFlip_eq_mass (b : Boundary) (K g h : ℝ)
    (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (S : Finset (Site L)) (i : Site L) (w : Fin m → MeshRecord B N)
    (y x : SpinConfig (Site L)) (y₀ : MeshRod m N) :
    let μ := meshQueryWeight b K g h S B (m := m) (N := N)
    let z := meshQueryStart S y₀ w y x
    ‖meshConditionalFlip b K g h S i w y x‖ =
      queryMass μ ∅ (meshRow z (flip i y)) / queryMass μ ∅ z := by
  simp only [meshConditionalFlip, Matrix.of_apply, meshQueryMass_empty, meshRow,
    meshQueryStart, Equiv.symm_apply_apply, norm_div,
    Complex.norm_of_nonneg (meshBridgeMass_pos b S K g h hg hh hm hN _ _ _).le]

/-- Summing all pairs of prescribed center histories bounds the whole
conditional flip. A fragmented exterior need not occur in the full path law. -/
theorem MeshWallComparison.ratio (hw : MeshWallComparison b K g h S B m N t δ)
    (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    {i : Site L} (hi : i ∈ S) (hd : ∀ j : ↥B, rodBoxDistance b i j.val = t)
    (y x : SpinConfig (Site L)) (w w' : Fin m → MeshRecord B N) :
    ‖meshConditionalFlip b K g h S i w y x‖ ≤
      (1+δ) * ‖meshConditionalFlip b K g h S i w' y x‖ := by
  let y₀ : MeshRod m N := fun _ _ => false
  let z := fun v : Fin m → MeshRecord B N => meshQueryStart S y₀ v y x
  let μ := meshQueryWeight b K g h S B (m := m) (N := N)
  have hp (v) : 0 < queryMass μ ∅ (z v) := by
    rw [meshQueryMass_empty]
    exact meshBridgeMass_pos _ _ _ _ _ hg hh hm hN _ _ _
  rw [meshConditionalFlip_eq_mass b K g h hg hh hm hN S i w y x y₀,
    meshConditionalFlip_eq_mass b K g h hg hh hm hN S i w' y x y₀, ← mul_div_assoc,
    div_le_div_iff₀ (hp w) (hp w'), mul_assoc]
  exact hw.mass ⟨i,hi⟩ hd (z w) (z w') rfl (flip i y)
    (fun _ hj => flip_apply_ne hj y)

end TFIMCKG
