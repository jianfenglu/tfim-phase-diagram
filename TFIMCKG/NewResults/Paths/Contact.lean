module

public import TFIMCKG.NewResults.Paths.Slice
public import TFIMCKG.DisorderedWorldlineInterior
public import TFIMCKG.NewResults.Erasure.Box
import TFIMCKG.DisorderedObservationRelocation

/-! One-step spatial factorization for Appendix L.3.1, pp. 161–162, L5898 and L5908.
The diagonal is on the right, so the interior field uses the incoming exterior spin.
All bonds meeting the interior are counted in its factor, including cut bonds. -/

@[expose] public noncomputable section

namespace TFIMCKG

variable {L : ℕ}

/-- Interior transfer with the incoming exterior configuration fixed. -/
def meshInteriorStep (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    (ξ : SpinConfig (SpinOutside S)) (y x : SpinConfig S) : ℝ :=
  (∏ i : S, transverseKernelFactor (h * g) (y i) (x i)) *
    Real.exp (h * K * ∑ e ∈ disorderedTouchedBonds b S,
      ∏ i ∈ e, spin ((spinRegisterSplit S).symm (x, ξ) i))

/-- Transfer of the exterior spins and the bonds disjoint from the interior. -/
def meshExteriorStep (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    (v w : SpinConfig (SpinOutside S)) : ℝ :=
  (∏ i : SpinOutside S, transverseKernelFactor (h * g) (v i) (w i)) *
    Real.exp (h * K * ∑ e ∈ disorderedUntouchedBonds b S,
      ∏ i ∈ e.subtype (· ∉ S), spin (w i))

private theorem bondSum_split_at_cut (b : Boundary) (S : Finset (Site L))
    (x : SpinConfig S) (w : SpinConfig (SpinOutside S)) :
    bondSum b ((spinRegisterSplit S).symm (x, w)) =
      (∑ e ∈ disorderedTouchedBonds b S, ∏ i ∈ e, spin ((spinRegisterSplit S).symm (x, w) i)) +
      ∑ e ∈ disorderedUntouchedBonds b S, ∏ i ∈ e.subtype (· ∉ S), spin (w i) := by
  rw [bondSum, ← Finset.sum_filter_not_add_sum_filter _ (fun e => Disjoint e S)]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro e he
  have hout : ∀ i ∈ e, i ∉ S := fun _ hi => Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hi
  rw [← Finset.prod_subtype_of_mem _ hout]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [spinRegisterSplit, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right i.property]

/-- Exact factorization of a matrix entry for either boundary and any cut. -/
theorem meshSlice_split (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    (y x : SpinConfig S) (v w : SpinConfig (SpinOutside S)) :
    meshSlice L b K g h ((spinRegisterSplit S).symm (y, v)) ((spinRegisterSplit S).symm (x, w)) =
      (meshInteriorStep b S K g h w y x : ℂ) * (meshExteriorStep b S K g h v w : ℂ) := by
  rw [meshSlice, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mul_diagonal,
    ← disorderedMeshFlip, disorderedObservation_transverse_split,
    disorderedSameMesh_transverse_entry, disorderedSameMesh_transverse_entry]
  simp only [Pi.exp_def, Pi.smul_apply, Complex.real_smul]
  rw [← Complex.ofReal_mul h, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
    ← mul_assoc h K, bondSum_split_at_cut,
    mul_add, Real.exp_add, Complex.ofReal_mul, mul_mul_mul_comm]
  simp only [meshInteriorStep, meshExteriorStep, Complex.ofReal_mul]

private theorem transverseKernelFactor_pos {t : ℝ} (ht : 0 < t) (a b : Bool) :
    0 < transverseKernelFactor t a b := by
  rw [transverseKernelFactor_eq_ising t ht]
  exact mul_pos (trotterTemporalPrefactor_pos t) (Real.exp_pos _)

theorem meshInteriorStep_pos (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    (hg : 0 < g) (hh : 0 < h) (ξ : SpinConfig (SpinOutside S)) (y x : SpinConfig S) :
    0 < meshInteriorStep b S K g h ξ y x :=
  mul_pos (Finset.prod_pos fun _ _ => transverseKernelFactor_pos (mul_pos hh hg) _ _)
    (Real.exp_pos _)

theorem meshExteriorStep_pos (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    (hg : 0 < g) (hh : 0 < h) (v w : SpinConfig (SpinOutside S)) :
    0 < meshExteriorStep b S K g h v w :=
  mul_pos (Finset.prod_pos fun _ _ => transverseKernelFactor_pos (mul_pos hh hg) _ _)
    (Real.exp_pos _)

/-- The only exterior data entering the interior weight lie on the separator. -/
theorem meshInteriorStep_congr (b : Boundary) (S : Finset (Site L)) (K g h : ℝ)
    {B : Finset (Site L)} (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    {ξ η : SpinConfig (SpinOutside S)} (hx : ∀ u : SpinOutside S, u.val ∈ B → ξ u = η u)
    (y x : SpinConfig S) :
    meshInteriorStep b S K g h ξ y x = meshInteriorStep b S K g h η y x := by
  unfold meshInteriorStep
  refine congrArg (fun z => _ * Real.exp (h * K * z)) (Finset.sum_congr rfl ?_)
  intro e he
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hmem : i ∈ S
  · simp only [spinRegisterSplit, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hmem]
  · simp only [spinRegisterSplit, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hmem]
    exact congrArg spin (hx ⟨i, hmem⟩ ((Finset.mem_union.mp (hsep e he hi)).resolve_left hmem))

/-- The neighbour ring contains every exterior endpoint of a bond meeting the box. -/
theorem rodBoxInterior_touchedBonds_subset (b : Boundary) (i : Site L) (r : ℕ) :
    ∀ e ∈ disorderedTouchedBonds b (rodBoxInterior b i r),
      e ⊆ rodBoxInterior b i r ∪ rodBoxRing b i r := by
  intro e he y hy
  obtain ⟨hb, htouch⟩ := Finset.mem_filter.mp he
  obtain ⟨x, hx, hin⟩ := Finset.not_disjoint_iff.mp htouch
  exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr (rodBoxRing_separates hb hx hy hin))

end TFIMCKG
