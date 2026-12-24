module

public import TFIMCKG.NewResults.Paths.Split
public import TFIMCKG.NewResults.Paths.Contact

/-! Positive open interior transfer and arbitrary exterior coefficient
on finite fragmented paths, L5908. Only the positive pinned interior
mass will be used for normalization. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {L m N : ℕ} (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)

def meshBridgeWeight (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S)
    (u : MeshChain S m N) : ℝ :=
  (meshSeams 1 u y x).re *
    ∏ j : Fin m, ∏ k : Fin N,
      meshInteriorStep b S K g h (v j k.succ) (u j k.castSucc) (u j k.succ)

def meshBridgeMass (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) : ℝ :=
  ∑ u, meshBridgeWeight b S K g h v y x u

def meshExteriorWeight (V : SpinCutMatrix (SpinOutside S))
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig (SpinOutside S)) : ℂ :=
  meshSeams V v y x *
    ∏ j : Fin m, ∏ k : Fin N, (meshExteriorStep b S K g h (v j k.castSucc) (v j k.succ) : ℂ)

theorem meshBridgeWeight_nonneg (hg : 0 < g) (hh : 0 < h)
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) (u : MeshChain S m N) :
    0 ≤ meshBridgeWeight b S K g h v y x u := by
  refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    (meshInteriorStep_pos b S K g h hg hh _ _ _).le)
  rw [meshSeams_one]
  split <;> simp

theorem meshBridgeMass_pos (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) :
    0 < meshBridgeMass b S K g h v y x := by
  obtain ⟨u,hu⟩ := meshSeams_one_attained hm hN y x
  refine Finset.sum_pos' (fun z _ => meshBridgeWeight_nonneg b S K g h hg hh v y x z)
    ⟨u,Finset.mem_univ _,?_⟩
  rw [meshBridgeWeight, hu, Complex.one_re, one_mul]
  exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
    meshInteriorStep_pos b S K g h hg hh _ _ _

theorem meshBridgeWeight_congr {B : Finset (Site L)}
    (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    {v v' : MeshChain (SpinOutside S) m N}
    (hv : ∀ j t (i : SpinOutside S), i.val ∈ B → v j t i = v' j t i)
    (y x : SpinConfig S) (u : MeshChain S m N) :
    meshBridgeWeight b S K g h v y x u = meshBridgeWeight b S K g h v' y x u := by
  unfold meshBridgeWeight
  congr 1
  exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ =>
    meshInteriorStep_congr b S K g h hsep (hv j k.succ) _ _

/-- The exterior coefficient is independent of all interior histories. -/
theorem mesh_contribution_split (V : SpinCutMatrix (SpinOutside S))
    (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N)
    (y x : SpinConfig (Site L)) :
    meshSeams (spinEmbedExterior S V) (meshJoin S u v) y x *
        meshBulk (meshSlice L b K g h) (meshJoin S u v) =
      (meshBridgeWeight b S K g h v (spinRegisterSplit S y).1 (spinRegisterSplit S x).1 u : ℂ) *
        meshExteriorWeight b S K g h V v (spinRegisterSplit S y).2 (spinRegisterSplit S x).2 := by
  have hr (p q : SpinConfig S) : ((meshSeams 1 u p q).re : ℂ) = meshSeams 1 u p q := by
    rw [meshSeams_one]
    split <;> simp
  rw [meshSeams_join, meshBridgeWeight, meshExteriorWeight, meshBulk]
  simp only [meshJoin, disorderedPathJoin, meshSlice_split, Finset.prod_mul_distrib,
    Complex.ofReal_mul, Complex.ofReal_prod, hr]
  ring

theorem meshBridgeWeight_profile {B : Finset (Site L)}
    (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) (u : MeshChain S m N) :
    meshBridgeWeight b S K g h (meshProfile S B (meshExteriorRead S B v)) y x u =
      meshBridgeWeight b S K g h v y x u :=
  meshBridgeWeight_congr b S K g h hsep
    (meshProfile_join S B (fun _ _ _ => false) v) y x u

theorem meshBridgeMass_profile {B : Finset (Site L)}
    (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig S) :
    meshBridgeMass b S K g h (meshProfile S B (meshExteriorRead S B v)) y x =
      meshBridgeMass b S K g h v y x :=
  Finset.sum_congr rfl fun _ _ => meshBridgeWeight_profile b S K g h hsep v y x _

end TFIMCKG
