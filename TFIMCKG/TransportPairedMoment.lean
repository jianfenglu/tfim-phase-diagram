module
public import TFIMCKG.ProductPairedQubits
public import TFIMCKG.TransportColumnShells

/-! Collective fourth-moment transport on paired qubits. Only scalar
one-qubit reverse locality is required, with eighth-order spatial decay.
The common constants precede the lattice volume and column-index type. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker
universe uCol

private theorem tpHalfPow (d p : ℕ) :
    (1+(d:ℝ))^p ≤ (2:ℝ)^p*(1+((d/2:ℕ):ℝ))^p := by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hh : d+1≤2*(d/2+1) := by omega
  exact_mod_cast (by omega : 1+d≤2*(1+d/2))

private theorem tpHalfDisjoint {L : ℕ} (b : Boundary) (x y : Site L) {r : ℕ}
    (hr : r≤(tfimCutGraph L b).dist x y) :
    Disjoint (excitationPairedSet (spinLightConeBall b y ((tfimCutGraph L b).dist x y/2)) : Set (Site L×Bool))
       (excitationPairedSet (spinLightConeBall b x (r/2)) : Set (Site L×Bool)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hy := (mem_spinLightConeBall_iff_dist b y z.1 _).mp (Finset.mem_product.mp hz).1
  have hx := (mem_spinLightConeBall_iff_dist b x z.1 _).mp (Finset.mem_product.mp hw).1
  have ht := (tfimCutGraph_reachable b x z.1).dist_triangle_left y
  rw [SimpleGraph.dist_comm (G:=tfimCutGraph L b) (u:=z.1) (v:=y)] at ht
  omega

/-- Quantitative rectangular amplification of the locality of Appendix A
Proposition 5.5. It is enough to use its ordinary inverse-direction
conclusion for single Pauli observables, not arbitrary rectangular ancillas.
The input column is tested uniformly as a whole. -/
theorem paired_column_transport_fourth_moment :
    ∃ D : ℝ,0≤D ∧ ∀ (L : ℕ) (b : Boundary) {κ : Type uCol} [Fintype κ]
      (T : SpinCutMatrix (Site L×Bool) ≃⋆ₐ[ℂ] SpinCutMatrix (Site L×Bool)) (U : ℝ),0≤U →
    (∀ (y : Site L) (a k : Bool) (w : ℕ),∃ V : SpinCutMatrix (Site L×Bool),
      V∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b y w) : Set (Site L×Bool)) ∧
      ‖T.symm (regionalXZ (y,a) k)-V‖≤U/(1+(w:ℝ))^8) →
    ∀ (x : Site L) (A : κ→SpinCutMatrix (Site L×Bool)) (M : ℝ),0≤M →
    (∀ w : ℕ,∃ P : κ→SpinCutMatrix (Site L×Bool),
      (∀j,P j∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b x w) : Set (Site L×Bool))) ∧
      ‖regionalKrausColumn P‖≤M ∧ ‖regionalKrausColumn (fun j=>A j-P j)‖≤M/(1+(w:ℝ))^4) →
    ∀ r : ℕ,∃ B : κ→SpinCutMatrix (excitationPairedSet (spinLightConeBall b x r)),
      ‖regionalKrausColumn (fun j=>T (A j)-spinEmbedInterior _ (B j))‖ ≤
        ((16+D*U)*M)/(1+(r:ℝ))^4 := by
  obtain ⟨G,hG,hgeo⟩ := spinGraph_pow8_exterior_tail
  refine ⟨1024*G,mul_nonneg (by norm_num) hG,?_⟩
  intro L b κ _ T U hU hrev x A M hM hA r
  let S := spinLightConeBall b x r
  let d (y : Site L) := (tfimCutGraph L b).dist x y
  let f (y : Site L) := 1/(1+((d y):ℝ))^8
  obtain ⟨P,hP,hN,hE⟩ := hA (r/2)
  let ε (y : SpinOutside (excitationPairedSet S)) (_k : Bool) := (256*U)*f y.1.1
  have hε (y : SpinOutside (excitationPairedSet S)) (k : Bool) :
      ∃ V, (∀j,Commute V (P j)) ∧ ‖T.symm (regionalXZ y.1 k)-V‖≤ε y k := by
    have hout : y.1.1∉S := fun h=>y.2 (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
    have hr : r≤d y.1.1 := Nat.le_of_not_gt (fun h=>hout ((mem_spinLightConeBall_iff_dist b x y.1.1 r).mpr h))
    obtain ⟨V,hV,hB⟩ := hrev y.1.1 y.1.2 k (d y.1.1/2)
    refine ⟨V,fun j=>commute_of_spinCutAlgebra_disjoint (tpHalfDisjoint b x y.1.1 hr) hV (hP j),hB.trans ?_⟩
    let m := d y.1.1
    change U/(1+((m/2:ℕ):ℝ))^8 ≤ (256*U)*(1/(1+(m:ℝ))^8)
    rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hp := tpHalfPow m 8
    norm_num at hp
    calc
      _ ≤ U*(256*(1+((m/2:ℕ):ℝ))^8) := mul_le_mul_of_nonneg_left hp hU
      _ = _ := by ring
  obtain ⟨B,hB⟩ := transportColumn_of_single_testers T A P (excitationPairedSet S) ε hε
  refine ⟨B,hB.trans ?_⟩
  have hsum : (∑y,∑k, ε y k) = 1024*U*(∑y : SpinOutside S,f y.1) := by
    dsimp only [ε]
    simp only [←Finset.mul_sum]
    rw [excitationPaired_tail_eq_four]; ring
  have hp : (0:ℝ)<(1+(r:ℝ))^4 := by positivity
  have hgeo' : (∑ y : SpinOutside S,f y.1)≤G/(1+(r:ℝ))^4 := (le_div_iff₀ hp).mpr
    (by rw [mul_comm];exact hgeo L b x r)
  have hnear : M/(1+((r/2:ℕ):ℝ))^4≤(16*M)/(1+(r:ℝ))^4 := by
    rw [div_le_div_iff₀ (by positivity) hp]
    have hh := tpHalfPow r 4
    norm_num at hh
    calc
      _ ≤ M*(16*(1+((r/2:ℕ):ℝ))^4) := mul_le_mul_of_nonneg_left hh hM
      _ = _ := by ring
  rw [hsum]
  calc
    _ ≤ (16*M)/(1+(r:ℝ))^4 + (1024*U*(G/(1+(r:ℝ))^4))*M :=
      add_le_add (hE.trans hnear) (mul_le_mul (mul_le_mul_of_nonneg_left hgeo' (by positivity)) hN (norm_nonneg _) (by positivity))
    _ = _ := by ring

end TFIMCKG
