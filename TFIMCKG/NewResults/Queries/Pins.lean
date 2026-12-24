module

public import TFIMCKG.NewResults.Queries.Mesh

/-!
# Support of pinned mesh queries

The interior rods must match at every seam and at both fixed endpoints.
The exterior profiles in Appendix L.2.5, pp. 158–160, L5834–L5849, may
be fragmented arbitrarily. They affect the weights but impose no
additional support constraints.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {ι : Type*} {L m N : ℕ}

/-- Starting at the output row, each fragment must join its predecessor.
The last fragment ends at the input column. -/
def rodAdmissible (y x : Bool) (u : MeshRod m N) : Prop :=
  let ends : Fin (m + 1) → Bool := Fin.cons y fun j => u j (Fin.last N)
  (∀ j : Fin m, ends j.castSucc = u j 0) ∧ ends (Fin.last m) = x

theorem meshSeams_one_eq_one_iff [Fintype ι] (u : MeshChain ι m N) (y x : SpinConfig ι) :
    meshSeams 1 u y x = 1 ↔
      ∀ i, rodAdmissible (y i) (x i) (meshChainRods ι m N u i) := by
  have he (i : ι) (j : Fin (m + 1)) :
      (Fin.cons (y i) (fun k : Fin m => u k (Fin.last N) i) : Fin (m + 1) → Bool) j =
        meshEnds y u j i :=
    congrFun (Fin.comp_cons (fun p : SpinConfig ι => p i) y (fun k => u k (Fin.last N))).symm j
  rw [meshSeams_one, one_ne_zero.ite_eq_left_iff]
  change _ ↔ ∀ i, rodAdmissible (y i) (x i) (fun j k => u j k i)
  simp only [rodAdmissible, he, funext_iff, forall_and]
  exact and_congr forall_comm Iff.rfl

/-- A single choice of interior rods for each pair of endpoints, shared
by all exterior configurations and all sets of pins. -/
def meshFilling (S : Finset (Site L)) (hm : 0 < m) (hN : 0 < N) (p : MeshEndpoints L) :
    ↥S → MeshRod m N :=
  meshChainRods S m N (meshSeams_one_attained hm hN
    (spinRegisterSplit S p.1).1 (spinRegisterSplit S p.2).1).choose

theorem meshFilling_admissible (S : Finset (Site L)) (hm : 0 < m) (hN : 0 < N)
    (p : MeshEndpoints L) (i : ↥S) :
    rodAdmissible (p.1 i.val) (p.2 i.val) (meshFilling S hm hN p i) :=
  (meshSeams_one_eq_one_iff _ _ _).mp (meshSeams_one_attained hm hN
    (spinRegisterSplit S p.1).1 (spinRegisterSplit S p.2).1).choose_spec i

variable (b : Boundary) (K g h : ℝ)

theorem meshBridgeWeight_pos_iff (S : Finset (Site L)) (hg : 0 < g) (hh : 0 < h)
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) (u : MeshChain S m N) :
    0 < meshBridgeWeight b S K g h v y x u ↔
      ∀ i, rodAdmissible (y i) (x i) (meshChainRods S m N u i) := by
  rw [← meshSeams_one_eq_one_iff, meshBridgeWeight,
    mul_pos_iff_of_pos_right (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
      meshInteriorStep_pos b S K g h hg hh _ _ _), meshSeams_one]
  split <;> simp

theorem meshQueryWeight_pos_iff (hg : 0 < g) (hh : 0 < h)
    (S B : Finset (Site L)) (z : MeshQuery S B m N) :
    0 < meshQueryWeight b K g h S B z ↔
      ∀ i : ↥S, rodAdmissible (z.1.1 i.val) (z.1.2 i.val) (z.2.2 i) :=
  meshBridgeWeight_pos_iff b K g h S hg hh _ _ _ _

variable {S B : Finset (Site L)}

/-- Unpinned sites can always be filled, independently of the exterior. -/
theorem meshQueryMass_pos_iff (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (P : Finset ↥S) (z : MeshQuery S B m N) :
    0 < queryMass (meshQueryWeight b K g h S B) P z ↔
      ∀ i ∈ P, rodAdmissible (z.1.1 i.val) (z.1.2 i.val) (z.2.2 i) := by
  have hμ := meshQueryWeight_nonneg (m := m) (N := N) b K g h hg hh S B
  constructor
  · intro hz i hi
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((sum_queryProb_eq_one hz).trans_ne one_ne_zero)
    rw [← queryProb_pins hu i hi]
    exact (meshQueryWeight_pos_iff b K g h hg hh S B (z.1, z.2.1, u)).mp
      (queryProb_weight_pos (z := z) hμ hu) i
  · intro hp
    let u := P.piecewise z.2.2 (meshFilling S hm hN z.1)
    refine queryMass_pos_of_pins (y := u) hμ (fun i hi =>
      Finset.piecewise_eq_of_mem _ _ _ hi) ?_
    apply (meshQueryWeight_pos_iff b K g h hg hh S B _).mpr
    intro i
    by_cases hi : i ∈ P
    · simpa only [u, Finset.piecewise_eq_of_mem _ _ _ hi] using hp i hi
    · simpa only [u, Finset.piecewise_eq_of_notMem _ _ _ hi] using
        meshFilling_admissible S hm hN z.1 i

/-- Replacing the shell by the fixed filling preserves feasibility, even
if some shell sites were already pinned. -/
theorem meshQueryMass_union_put_filling_pos (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (P D : Finset ↥S) (z : MeshQuery S B m N)
    (hz : 0 < queryMass (meshQueryWeight b K g h S B) (P ∪ D) z) :
    0 < queryMass (meshQueryWeight b K g h S B) (P ∪ D)
      (queryPut D z (meshFilling S hm hN z.1)) := by
  rw [meshQueryMass_pos_iff b K g h hg hh hm hN] at hz ⊢
  intro i hi
  by_cases hd : i ∈ D
  · simpa only [queryPut, Finset.piecewise_eq_of_mem _ _ _ hd] using
      meshFilling_admissible S hm hN z.1 i
  · simpa only [queryPut, Finset.piecewise_eq_of_notMem _ _ _ hd] using hz i hi

end TFIMCKG
