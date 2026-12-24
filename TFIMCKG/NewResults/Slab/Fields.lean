module

public import TFIMCKG.NewResults.Queries.Forms
public import TFIMCKG.NewResults.Slab.Graph
public import TFIMCKG.NewResults.Slab.Chronology

/-!
# Signed fields on the open slab

Appendix L.3, p. 162, L5910. Restricting a slab configuration to the
interior turns the mesh tilt into a signed field on slab vertices plus
a constant. Labels at the same vertex contribute additively.
-/

@[expose] public section
namespace TFIMCKG

variable {L : ℕ}

/-- Read the interior rods from the consecutive layers of the open slab. -/
def slabRead (S : Finset (Site L)) (m N : ℕ)
    (s : SpinConfig (FKTrotterVertex L (m * N))) : MeshInterior S m N :=
  fun i => slabRod m N (fun k => s (i.val, k))

variable {S : Finset (Site L)} {m N : ℕ}

theorem slabRead_succ (s : SpinConfig (FKTrotterVertex L (m * N)))
    (i : ↥S) (j : Fin m) (k : Fin N) :
    slabRead S m N s i j k.succ = s (i.val, (finProdFinEquiv (j, k)).succ) := by
  rw [slabRead, slabRod, slabTimeIndex_succ]

private theorem slabField {p : Site L → Prop} {A : MeshInterior S m N → ℝ} {M : ℝ}
    (hA : MeshField p A M) :
    ∃ (d : ℝ) (H : FKTrotterVertex L (m * N) → ℝ),
      ∀ s : SpinConfig (FKTrotterVertex L (m * N)),
        A (slabRead S m N s) = d + ∑ i, H i * spin (s i) := by
  obtain ⟨I, inst, X, c, rfl, hx, -⟩ := hA
  have hX (t : I) : ∃ (d : ℝ) (H : FKTrotterVertex L (m * N) → ℝ),
      ∀ s : SpinConfig (FKTrotterVertex L (m * N)),
        X t (slabRead S m N s) = d + ∑ i, H i * spin (s i) := by
    obtain ⟨i, -, hi⟩ := hx t
    rcases hi with ⟨u, hu⟩ | ⟨hi, j, k, hv⟩
    · refine ⟨u, fun _ => 0, fun s => ?_⟩
      simp only [hu, zero_mul, Finset.sum_const_zero, add_zero]
    · refine ⟨0, Pi.single (i, (finProdFinEquiv (j, k)).succ) 1, fun s => ?_⟩
      simp only [hv, slabRead_succ, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Fintype.sum_ite_eq', zero_add]
  choose d H h using hX
  refine ⟨∑ t, c t * d t, fun i => ∑ t, c t * H t i, fun s => ?_⟩
  simp only [h, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- A linear combination of two mesh fields gives a single signed field
on the slab, up to an additive constant independent of the configuration. -/
theorem slabFields {p q : Site L → Prop} {A B : MeshInterior S m N → ℝ} {M M' : ℝ}
    (hA : MeshField p A M) (hB : MeshField q B M') (a b : ℝ) :
    ∃ (d : ℝ) (H : FKTrotterVertex L (m * N) → ℝ),
      ∀ s : SpinConfig (FKTrotterVertex L (m * N)),
        a * A (slabRead S m N s) + b * B (slabRead S m N s) =
          d + ∑ i, H i * spin (s i) := by
  obtain ⟨d, H, h⟩ := slabField hA
  obtain ⟨e, G, g⟩ := slabField hB
  refine ⟨a * d + b * e, fun i => a * H i + b * G i, fun s => ?_⟩
  simp only [h, g, mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  rw [add_add_add_comm]

end TFIMCKG
