module

public import TFIMCKG.NewResults.Queries.Mixed
public import TFIMCKG.NewResults.Queries.Wall

/-!
# Changing one center and a distant shell

A nearest-neighbor bond cannot meet both changes. Thus the four
spatial actions satisfy the exact relation required by the interpolation
and the two temporal factors at each fixed site occur on both sides.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N t : ℕ} {S B : Finset (Site L)} {P : Finset ↥S} {i : ↥S}
  {b : Boundary} {K h g c C : ℝ} {z z' : MeshQuery S B m N}

def meshPrescribe (z : MeshQuery S B m N) (i : ↥S) (y : SpinConfig (Site L))
    (u : MeshRod m N) : MeshQuery S B m N :=
  queryPut {i} (meshRow z y) (fun _ => u)

theorem meshPrescribe_center (P : Finset ↥S) (z : MeshQuery S B m N) (i : ↥S)
    (y : SpinConfig (Site L)) (u v : MeshRod m N)
    (x : MeshInterior S m N) (s : Site L) (hs : s ∉ ({i.val} : Finset (Site L))) :
    meshFrozen (insert i P) (meshPrescribe z i z.1.1 v) x s =
      meshFrozen (insert i P) (meshPrescribe z i y u) x s := by
  refine meshFrozen_eq_of_agree ?_ ?_ x
  case refine_2 => exact fun _ _ => rfl
  intro j _ hj
  have hji : j ≠ i := by
    rintro rfl
    exact hs (Finset.mem_singleton.mpr hj.symm)
  simp [meshPrescribe, queryPut, meshRow, hji]

theorem meshPrescribe_wall
    (hp : ∀ j ∈ P, rodBoxDistance b i.val j.val ≠ t → z.2.2 j = z'.2.2 j)
    (hb : ∀ j : ↥B, rodBoxDistance b i.val j.val ≠ t → z.2.1 j = z'.2.1 j)
    (y y' : SpinConfig (Site L)) (u : MeshRod m N)
    (x : MeshInterior S m N) (s : Site L) (hs : s ∉ rodBoxRing b i.val t) :
    meshFrozen (insert i P) (meshPrescribe z' i y' u) x s =
      meshFrozen (insert i P) (meshPrescribe z i y u) x s := by
  have hn : rodBoxDistance b i.val s ≠ t := mt mem_rodBoxRing.mpr hs
  refine meshFrozen_eq_of_agree ?_ ?_ x
  case refine_2 => exact fun j hj => (hb j (hj.symm ▸ hn)).symm
  intro j hj hj'
  by_cases hji : j = i
  · simp [meshPrescribe, queryPut, hji]
  have h := (hp j ((Finset.mem_insert.mp hj).resolve_left hji) (hj'.symm ▸ hn)).symm
  simp [meshPrescribe, queryPut, meshRow, hji,h]

theorem meshPinTime_cross (g h : ℝ) (P : Finset ↥S) (i : ↥S) (he : z.1 = z'.1)
    {y : SpinConfig (Site L)} (hy : ∀ j, j ≠ i.val → y j = z.1.1 j) (u v : MeshRod m N) :
    let Q := insert i P
    meshPinTime g h Q (meshPrescribe z i y u) * meshPinTime g h Q (meshPrescribe z' i z'.1.1 v) =
    meshPinTime g h Q (meshPrescribe z' i y u) * meshPinTime g h Q (meshPrescribe z i z.1.1 v) := by
  intro Q
  rw [meshPinTime, meshPinTime, meshPinTime, meshPinTime, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [meshPrescribe, meshRow, queryPut, hj, he]
  have hji : j.val ≠ i.val := fun h => hj (Subtype.ext h)
  simp only [meshPrescribe, queryPut, meshRow, hy j.val hji, he,
    Finset.piecewise_eq_of_notMem _ _ _ (mt Finset.mem_singleton.mp hj)]
  exact mul_comm _ _

private theorem meshRodAction_add_separated (b : Boundary) (S : Finset (Site L)) (K h : ℝ)
    (i : Site L) (ht : 4 ≤ t) (f g u v : Site L → MeshRod m N)
    (hctr : ∀ s, s ∉ ({i} : Finset (Site L)) → f s = v s ∧ g s = u s)
    (hwall : ∀ s, s ∉ rodBoxRing b i t → f s = u s ∧ g s = v s) :
    meshRodAction b S K h f + meshRodAction b S K h g =
      meshRodAction b S K h u + meshRodAction b S K h v := by
  simp only [meshRodAction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : i ∈ e
  · have H (s) (hs : s ∈ e) := hwall s (by
      have hd := rodBoxDistance_edge b i (Finset.mem_filter.mp he).1 hi hs
      rw [rodBoxDistance_self] at hd
      rw [mem_rodBoxRing]
      omega)
    exact congrArg₂ (· + ·)
      (congrArg (h*K * ·) (Finset.prod_congr rfl fun s hs => by rw [(H s hs).1]))
      (congrArg (h*K * ·) (Finset.prod_congr rfl fun s hs => by rw [(H s hs).2]))
  have H (s) (hs : s ∈ e) := hctr s (by
    intro hsi
    exact hi (Finset.mem_singleton.mp hsi ▸ hs))
  rw [add_comm]
  exact congrArg₂ (· + ·)
    (congrArg (h*K * ·) (Finset.prod_congr rfl fun s hs => by rw [(H s hs).2]))
    (congrArg (h*K * ·) (Finset.prod_congr rfl fun s hs => by rw [(H s hs).1]))

theorem meshFrozenAction_cross (K h : ℝ) (ht : 4 ≤ t)
    (hp : ∀ j ∈ P, rodBoxDistance b i.val j.val ≠ t → z.2.2 j = z'.2.2 j)
    (hb : ∀ j : ↥B, rodBoxDistance b i.val j.val ≠ t → z.2.1 j = z'.2.1 j)
    (y : SpinConfig (Site L)) (u v : MeshRod m N) (x : MeshInterior S m N) :
    let F := fun Z : MeshQuery S B m N => meshFrozenAction b K h (insert i P) Z x
    F (meshPrescribe z i y u) + F (meshPrescribe z' i z'.1.1 v) =
      F (meshPrescribe z' i y u) + F (meshPrescribe z i z.1.1 v) := by
  intro F
  unfold F meshFrozenAction
  refine meshRodAction_add_separated b S K h i.val ht _ _ _ _ ?_ ?_
  · exact fun s hs => ⟨(meshPrescribe_center P z i y u v x s hs).symm,
      meshPrescribe_center P z' i y u v x s hs⟩
  exact fun s hs => ⟨(meshPrescribe_wall hp hb y y u x s hs).symm,
    meshPrescribe_wall hp hb z.1.1 z'.1.1 v x s hs⟩

/-- Covariance input for every feasible set of pins. The center will be one
of these pins during the four-corner calculation. -/
def MeshPinnedDecay (b : Boundary) (K g h : ℝ) (S B : Finset (Site L))
    (m N : ℕ) (c C : ℝ) : Prop :=
  ∀ P : Finset ↥S, ∀ z : MeshQuery S B m N, 0 < queryMass (meshQueryWeight b K g h S B) P z →
    MeshCovariance b c C (meshPinnedWeight b K g h P z)

private theorem mesh_center_change (b : Boundary) (K : ℝ) (hh : 0 < h)
    (htime : (m:ℝ) * N * h = 1/2) (P : Finset ↥S) (z : MeshQuery S B m N)
    (i : ↥S) (y : SpinConfig (Site L)) (u v : MeshRod m N) :
    MeshField (fun j => rodBoxDistance b i.val j ≤ 1)
      (fun x => meshFrozenAction b K h (insert i P) (meshPrescribe z i y u) x -
        meshFrozenAction b K h (insert i P) (meshPrescribe z i z.1.1 v) x) (8*|K|) := by
  refine (meshFrozenAction_field K hh htime
    (meshPrescribe_center P z i y u v) ?_).mono (by simp)
  intro e he hd s hs
  obtain ⟨j,hj,hji⟩ := Finset.not_disjoint_iff.mp hd
  rw [Finset.mem_singleton.mp hji] at hj
  simpa only [rodBoxDistance_self, Nat.zero_add] using rodBoxDistance_edge b i.val he hj hs

private theorem mesh_wall_change (K : ℝ) (hh : 0 < h)
    (htime : (m:ℝ) * N * h = 1/2) (ht : 4 ≤ t)
    (hp : ∀ j ∈ P, rodBoxDistance b i.val j.val ≠ t → z.2.2 j = z'.2.2 j)
    (hb : ∀ j : ↥B, rodBoxDistance b i.val j.val ≠ t → z.2.1 j = z'.2.1 j)
    (v : MeshRod m N) :
    MeshField (fun j => t ≤ rodBoxDistance b i.val j + 1)
      (fun x => meshFrozenAction b K h (insert i P) (meshPrescribe z i z.1.1 v) x -
        meshFrozenAction b K h (insert i P) (meshPrescribe z' i z'.1.1 v) x)
      (8*|K| * (8*t)) := by
  have hc : ((rodBoxRing b i.val t).card : ℝ) ≤ 8*t := by
    exact_mod_cast card_rodBoxRing_le b i.val (show 0 < t by omega)
  refine (meshFrozenAction_field K hh htime
    (meshPrescribe_wall hp hb z.1.1 z'.1.1 v) ?_).mono
    (mul_le_mul_of_nonneg_left hc (by positivity))
  intro e he hd s hs
  obtain ⟨j,hj,hji⟩ := Finset.not_disjoint_iff.mp hd
  exact (mem_rodBoxRing.mp hji).symm.le.trans (rodBoxDistance_edge b i.val he hs hj)

/-- The pointwise wall bound from a spatial covariance estimate, with
one factor for the center and at most 8t for the wall. The two fields
are separated by at least t−2 in box distance. -/
theorem MeshPinnedDecay.wall (H : MeshPinnedDecay b K g h S B m N c C)
    (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N) (hc : 0 < c) (hC : 0 ≤ C)
    (htime : (m:ℝ) * N * h = 1/2) (ht : 4 ≤ t) {δ : ℝ}
    (hδ : Real.exp (8*|K| * (8*|K| * (8*t)) * (C*Real.exp (-c*((t:ℝ)-2)))) ≤ 1+δ) :
    MeshWallComparison b K g h S B m N t δ := by
  unfold MeshWallComparison
  intro μ i P _hi z z' he hp hb y hy u v
  let Q := insert i P
  let Z := meshPrescribe z' i z'.1.1 v
  let U := meshPrescribe z' i y u
  let V := meshPrescribe z i z.1.1 v
  let W := meshPrescribe z i y u
  have he₁ : z'.1.1 = z.1.1 := congrArg Prod.fst he.symm
  have he₂ : z'.1.2 = z.1.2 := congrArg Prod.snd he.symm
  have hrow (j : ↥S) (hj : j ∉ Q) : z'.1.1 j.val = y j.val := by
    have hji : j.val ≠ i.val := fun eq => hj (Finset.mem_insert.mpr (Or.inl (Subtype.ext eq)))
    rw [he₁, hy _ hji]
  have hd (l s : Site L) (hl : rodBoxDistance b i.val l ≤ 1)
      (hs : t ≤ rodBoxDistance b i.val s + 1) :
      (t:ℝ)-2 ≤ rodBoxDistance b l s := by
    have hn : t ≤ rodBoxDistance b l s + 2 := by
      have := rodBoxDistance_triangle b i.val l s
      omega
    rw [sub_le_iff_le_add]
    exact_mod_cast hn
  have hcross := mesh_pinned_cross b K hg hh hm hN Q Z U V W hc hC (H Q Z)
    ⟨hrow,rfl⟩ ⟨fun j _ => congrFun he₁ j.val,he₂⟩ ⟨hrow,he₂⟩
    (meshPinTime_cross g h P i he hy u v) (meshFrozenAction_cross K h ht hp hb y u v)
    (mesh_center_change b K hh htime P z' i y u v) (mesh_wall_change K hh htime ht hp hb v) hd
  have hn (s) : 0 ≤ queryMass μ Q s :=
    queryMass_nonneg (meshQueryWeight_nonneg b K g h hg hh S B) Q s
  exact hcross.trans (mul_le_mul_of_nonneg_right hδ (mul_nonneg (hn U) (hn V)))

end TFIMCKG
