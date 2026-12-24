module

public import TFIMCKG.NewResults.Queries.Forms
public import TFIMCKG.NewResults.Queries.Transport
import TFIMCKG.SpinCutGeometry

/-!
# Cost of changing the prescribed rods

Only incident bonds can contribute. Each changed bond contributes two
one-spin fields, with coefficient at most twice the absolute bond
strength each. Each step uses its incoming spin at k.succ. At a seam the
preceding fragment supplies its final spin, and the following fragment
starts its spatial sum at index one.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N : ℕ} {S B U : Finset (Site L)} {b : Boundary} {K h : ℝ}
  {P : Finset ↥S} {z z' : MeshQuery S B m N}

theorem card_disorderedTouchedBonds_le (b : Boundary) (U : Finset (Site L)) :
    (disorderedTouchedBonds b U).card ≤ U.card * 4 := by
  have hs : disorderedTouchedBonds b U ⊆
      U.biUnion (fun i => (bonds L b).filter (fun e => i ∈ e)) := by
    intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp he
    obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp h₂
    exact Finset.mem_biUnion.mpr ⟨i,hu,Finset.mem_filter.mpr ⟨h₁,hi⟩⟩
  exact (Finset.card_le_card hs).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => card_tfim_bonds_at_site_le_four b i))

theorem meshFrozen_spin (P : Finset ↥S) (z : MeshQuery S B m N) (i : Site L)
    (j : Fin m) (k : Fin N) :
    MeshSpin i (fun x => spin (meshFrozen P z x i j k.succ)) := by
  by_cases hi : i ∈ S
  · by_cases hp : (⟨i,hi⟩ : ↥S) ∈ P
    · left
      exact ⟨spin (z.2.2 ⟨i,hi⟩ j k.succ), by simp [meshFrozen, meshRodAt, hi, hp]⟩
    right
    exact ⟨hi,j,k,by simp [meshFrozen, meshRodAt, hi, hp]⟩
  left
  refine ⟨spin (meshFrozen P z (fun _ _ _ => false) i j k.succ),?_⟩
  simp [meshFrozen, meshRodAt, hi]

theorem meshFrozen_coefficient (P : Finset ↥S) (z z' : MeshQuery S B m N)
    (i : Site L) (j : Fin m) (k : Fin N) :
    ∃ d : ℝ, |d| ≤ 2 ∧ ∀ x, spin (meshFrozen P z' x i j k.succ) -
      spin (meshFrozen P z x i j k.succ) = d := by
  let v : MeshInterior S m N := fun _ _ _ => false
  refine ⟨spin (meshFrozen P z' v i j k.succ) - spin (meshFrozen P z v i j k.succ),?_,?_⟩
  · have hs (x : Bool) : |spin x| = 1 := by cases x <;> simp [spin]
    exact (abs_sub _ _).trans (by rw [hs, hs]; norm_num)
  intro x
  by_cases hi : i ∈ S
  · by_cases hp : (⟨i,hi⟩ : ↥S) ∈ P <;> simp [meshFrozen, meshRodAt, hi, hp]
  simp [meshFrozen, meshRodAt, hi]

/-- The coefficient difference is constant because each incidence is
either fixed in both assignments, or sampled in both. -/
theorem meshFrozen_bond_field {p : Site L → Prop} (P : Finset ↥S)
    (z z' : MeshQuery S B m N) (K h : ℝ) (hh : 0 ≤ h)
    {e : Finset (Site L)} (he : e ∈ bonds L b) (hp : ∀ i ∈ e, p i)
    (j : Fin m) (k : Fin N) :
    MeshField p (fun x =>
      h*K * (∏ i ∈ e, spin (meshFrozen P z' x i j k.succ)) -
      h*K * (∏ i ∈ e, spin (meshFrozen P z x i j k.succ))) (4*h*|K|) := by
  obtain ⟨i,l,hil,rfl⟩ := Finset.card_eq_two.mp (card_bond he)
  obtain ⟨a,ha,hea⟩ := meshFrozen_coefficient P z z' i j k
  obtain ⟨d,hd,hed⟩ := meshFrozen_coefficient P z z' l j k
  have hf := (MeshField.single (hp l (by simp)) (meshFrozen_spin P z' l j k) (h*K*a)).add
    (MeshField.single (hp i (by simp)) (meshFrozen_spin P z i j k) (h*K*d))
  have hb : |h*K*a| + |h*K*d| ≤ 4*h*|K| := by
    simp only [abs_mul, abs_of_nonneg hh]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ h*|K|),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ h*|K|)]
  convert hf.mono hb using 1
  funext x
  simp only [Finset.prod_insert (show i ∉ ({l} : Finset (Site L)) by simpa using hil),
    Finset.prod_singleton, ← hea x, ← hed x]
  ring

/-- Spatial action after the frozen coordinates have been filled. -/
def meshFrozenAction (b : Boundary) (K h : ℝ) (P : Finset ↥S) (z : MeshQuery S B m N)
    (x : MeshInterior S m N) : ℝ := meshRodAction b S K h (meshFrozen P z x)

theorem meshFrozen_eq_of_agree {i : Site L}
    (hP : ∀ j ∈ P, j.val = i → z.2.2 j = z'.2.2 j)
    (hB : ∀ j : ↥B, j.val = i → z.2.1 j = z'.2.1 j) (x : MeshInterior S m N) :
    meshFrozen P z x i = meshFrozen P z' x i := by
  by_cases hi : i ∈ S
  · by_cases hp : (⟨i,hi⟩ : ↥S) ∈ P
    · simp only [meshFrozen, meshRodAt, dite_eq_left hi, Finset.piecewise_eq_of_mem _ _ _ hp,
        hP _ hp rfl]
    simp only [meshFrozen, meshRodAt, dite_eq_left hi, Finset.piecewise_eq_of_notMem _ _ _ hp]
  by_cases hb : i ∈ B
  · simp only [meshFrozen, meshRodAt, dite_eq_right hi, dite_eq_left hb, hB ⟨i,hb⟩ rfl]
  simp only [meshFrozen, meshRodAt, dite_eq_right hi, dite_eq_right hb]

/-- An incoming field from at most |U| changed rods during physical time
one half costs at most 8 |K| |U|, uniformly in the mesh size and all pins. -/
theorem meshFrozenAction_field {p : Site L → Prop} (K : ℝ) (hh : 0 < h)
    (htime : (m:ℝ) * N * h = 1 / 2)
    (heq : ∀ x i, i ∉ U → meshFrozen P z x i = meshFrozen P z' x i)
    (hp : ∀ e ∈ bonds L b, ¬Disjoint e U → ∀ i ∈ e, p i) :
    MeshField p (fun x => meshFrozenAction b K h P z' x - meshFrozenAction b K h P z x)
      (8*|K| * U.card) := by
  let D := (disorderedTouchedBonds b S).filter (fun e => ¬Disjoint e U)
  let W (e : Finset (Site L)) (j : Fin m) (k : Fin N) (x : MeshInterior S m N) :=
    h*K * (∏ i ∈ e, spin (meshFrozen P z' x i j k.succ)) -
    h*K * (∏ i ∈ e, spin (meshFrozen P z x i j k.succ))
  have hrewrite : (fun x => meshFrozenAction b K h P z' x - meshFrozenAction b K h P z x) =
      (fun x => ∑ e ∈ D, ∑ j, ∑ k, W e j k x) := by
    funext x
    simp only [meshFrozenAction, meshRodAction, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hd => ?_
    have hdis : Disjoint e U := not_not.mp (fun hx => hd (Finset.mem_filter.mpr ⟨he,hx⟩))
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => sub_eq_zero.mpr ?_
    exact congrArg ((h*K) * ·) (Finset.prod_congr rfl fun i hi => by
      rw [heq x i (Finset.disjoint_left.mp hdis hi)])
  rw [hrewrite]
  have hD : (D.card : ℝ) ≤ U.card * (4:ℝ) := by
    have hs : D ⊆ disorderedTouchedBonds b U := by
      intro e he
      obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1,he₂⟩
    exact_mod_cast (Finset.card_le_card hs).trans (card_disorderedTouchedBonds_le b U)
  have hb : (D.card : ℝ) * ((m:ℝ) * ((N:ℝ) * (4*h*|K|))) ≤ 8*|K| * U.card := by
    calc
      _ = D.card * (4*((m:ℝ)*N*h)*|K|) := by ring
      _ ≤ (U.card * (4:ℝ)) * (4*((m:ℝ)*N*h)*|K|) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by rw [htime]; ring
  refine MeshField.mono ?_ hb
  refine MeshField.sum D (fun e x => ∑ j, ∑ k, W e j k x) fun e he => ?_
  obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
  have hbond := (Finset.mem_filter.mp he₁).1
  have hm : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hN : (Finset.univ : Finset (Fin N)).card = N := by simp
  rw [← show ((Finset.univ : Finset (Fin m)).card : ℝ) = m by rw [hm],
    ← show ((Finset.univ : Finset (Fin N)).card : ℝ) = N by rw [hN]]
  refine MeshField.sum Finset.univ (fun j x => ∑ k, W e j k x) fun j _ => ?_
  exact MeshField.sum Finset.univ (W e j)
    (fun k _ => meshFrozen_bond_field P z z' K h hh.le hbond (hp e hbond he₂) j k)

end TFIMCKG
