module

public import TFIMCKG.NewResults.Paths.Conditional
public import TFIMCKG.NewResults.Queries.Boundary

/-!
# Site coordinates for the positive open interior law

A rod has every spin at every step of every fragment. In particular a
boundary assignment need not match across seams. The weight inside is
exactly the one in the signed replacement formula on p. 162.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {ι : Type*} {m N L : ℕ}

abbrev MeshRod (m N : ℕ) := Fin m → Fin (N + 1) → Bool

def meshChainRods (ι : Type*) (m N : ℕ) : MeshChain ι m N ≃ (ι → MeshRod m N) where
  toFun u i j k := u j k i
  invFun v j k i := v i j k
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decode every marked fragment, then transpose to site coordinates. -/
def meshRecordRods [DecidableEq ι] (B : Finset ι) (m N : ℕ) :
    (Fin m → MeshRecord B N) ≃ (↥B → MeshRod m N) where
  toFun w i j k := (meshCode B N).symm (w j) k i
  invFun v j := meshCode B N (fun k i => v i j k)
  left_inv w := funext fun j => (meshCode B N).apply_symm_apply (w j)
  right_inv v := by
    funext i j k
    exact congrFun (congrFun ((meshCode B N).symm_apply_apply (fun k i => v i j k)) k) i

/-- Embed a set of requested sites as addresses in its ambient region. -/
def meshAddresses {A S : Finset ι} (hA : A ⊆ S) : Finset ↥S :=
  A.attach.map (⟨fun i : ↥A => ⟨i.val,hA i.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun v : ↥S => v.val) e)⟩ : ↥A ↪ ↥S)

@[simp] theorem card_meshAddresses {A S : Finset ι} (hA : A ⊆ S) :
    (meshAddresses hA).card = A.card := by simp [meshAddresses]

@[simp] theorem mem_meshAddresses {A S : Finset ι} {hA : A ⊆ S} {i : ↥S} :
    i ∈ meshAddresses hA ↔ i.val ∈ A := by
  rw [meshAddresses, Finset.mem_map]
  exact ⟨fun ⟨j,_,h⟩ => by rw [← h]; exact j.property, fun hi => ⟨⟨i,hi⟩,Finset.mem_attach _ _,rfl⟩⟩

abbrev MeshEndpoints (L : ℕ) := SpinConfig (Site L) × SpinConfig (Site L)

abbrev MeshQuery {L : ℕ} (S B : Finset (Site L)) (m N : ℕ) :=
  QueryState (MeshEndpoints L) ↥B ↥S (MeshRod m N) (MeshRod m N)

variable {S B A : Finset (Site L)} (b : Boundary) (K g h : ℝ)

def meshQueryWeight (S B : Finset (Site L)) (z : MeshQuery S B m N) : ℝ :=
  meshBridgeWeight b S K g h (meshProfile S B ((meshRecordRods B m N).symm z.2.1))
    (spinRegisterSplit S z.1.1).1 (spinRegisterSplit S z.1.2).1
    ((meshChainRods S m N).symm z.2.2)

theorem meshQueryWeight_nonneg (hg : 0 < g) (hh : 0 < h)
    (S B : Finset (Site L)) (z : MeshQuery S B m N) :
    0 ≤ meshQueryWeight b K g h S B z :=
  meshBridgeWeight_nonneg b S K g h hg hh _ _ _ _

theorem meshQueryMass_empty (S B : Finset (Site L)) (z : MeshQuery S B m N) :
    queryMass (meshQueryWeight b K g h S B) ∅ z =
      meshBridgeMass b S K g h (meshProfile S B ((meshRecordRods B m N).symm z.2.1))
        (spinRegisterSplit S z.1.1).1 (spinRegisterSplit S z.1.2).1 := by
  rw [queryMass_eq_sum, meshBridgeMass, ← Equiv.sum_comp (meshChainRods S m N).symm]
  simp [meshQueryWeight]

/-- Pull an arbitrary endpoint-dependent test back to the site array. -/
def meshQueryTest (B : Finset (Site L)) (hA : A ⊆ S)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) (z : MeshQuery S B m N) : ℂ :=
  f (meshInteriorRead hA ((meshChainRods S m N).symm z.2.2)) z.1.1 z.1.2

theorem meshQueryTest_local (B : Finset (Site L)) (hA : A ⊆ S)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L))
    (hf : ∀ w y x, ‖f w y x‖ ≤ 1) : queryLocal ∅ (meshQueryTest B hA f) := by
  refine ⟨fun _ => hf _ _ _, ?_⟩
  intro z z' he hy _
  simp only [meshQueryTest, he, hy]

theorem meshQueryTest_congr (B : Finset (Site L)) (hA : A ⊆ S)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) (z z' : MeshQuery S B m N)
    (he : z.1 = z'.1) (hy : ∀ i ∈ meshAddresses hA, z.2.2 i = z'.2.2 i) :
    meshQueryTest B hA f z = meshQueryTest B hA f z' := by
  have ht : meshInteriorRead hA ((meshChainRods S m N).symm z.2.2) =
      meshInteriorRead hA ((meshChainRods S m N).symm z'.2.2) := by
    funext j
    apply congrArg (meshCode A N)
    funext k i
    exact congrFun (congrFun (hy ⟨i,hA i.property⟩ (mem_meshAddresses.mpr i.property)) j) k
  simp only [meshQueryTest, he, ht]

/-- The empty request acts as the identity. A test on no sites is constant
in the interior data, so the same expectation formula holds in this case. -/
theorem meshQueryTest_average (μ : MeshQuery S B m N → ℝ) (y₀ : MeshRod m N)
    (hA : A ⊆ S) (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) (z : MeshQuery S B m N)
    (hz : 0 < queryMass μ ∅ z) :
    resetKernel μ y₀ ∅ (meshAddresses hA) (meshQueryTest B hA f) z =
      ∑ u, (queryProb μ ∅ z u : ℂ) * meshQueryTest B hA f (z.1,z.2.1,u) := by
  by_cases ha : meshAddresses hA = ∅
  · rw [ha, resetKernel_empty, LinearMap.id_apply]
    have ht (u : ↥S → MeshRod m N) :
        meshQueryTest B hA f (z.1,z.2.1,u) = meshQueryTest B hA f z :=
      meshQueryTest_congr _ _ _ _ _ rfl (by simp [ha])
    simp only [ht, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_queryProb_eq_one hz,
      Complex.ofReal_one, one_mul]
  rw [resetKernel_apply_sample _ _ _ _ ha]
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  refine meshQueryTest_congr _ _ _ _ _ rfl fun i hi => ?_
  simp only [queryReset, Finset.empty_union, Finset.piecewise_eq_of_mem _ _ _ hi]

/-- The input to the signed functional has the actual endpoints, decoded
boundary records, and no previously returned values. -/
def meshQueryStart (S : Finset (Site L)) (y₀ : MeshRod m N) (w : Fin m → MeshRecord B N)
    (y x : SpinConfig (Site L)) : MeshQuery S B m N :=
  ((y,x), meshRecordRods B m N w, fun _ => y₀)

theorem meshQueryTest_conditional (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (y₀ : MeshRod m N) (hA : A ⊆ S)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L))
    (w : Fin m → MeshRecord B N) (y x : SpinConfig (Site L)) :
    resetKernel (meshQueryWeight b K g h S B) y₀ ∅ (meshAddresses hA)
      (meshQueryTest B hA f) (meshQueryStart S y₀ w y x) =
      meshConditional b K g h hA f w y x := by
  have hp : 0 < queryMass (meshQueryWeight b K g h S B) ∅ (meshQueryStart S y₀ w y x) := by
    rw [meshQueryMass_empty]
    exact meshBridgeMass_pos _ _ _ _ _ hg hh hm hN _ _ _
  rw [meshQueryTest_average _ _ _ _ _ hp, meshConditional, Matrix.of_apply]
  dsimp only
  rw [← Equiv.sum_comp (meshChainRods S m N).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [queryProb_eq_div, meshQueryMass_empty, meshQueryStart, meshQueryWeight,
    meshQueryTest, Equiv.symm_apply_apply, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, ite_true, Complex.ofReal_div, div_mul_eq_mul_div]
  rw [mul_comm]

end TFIMCKG
