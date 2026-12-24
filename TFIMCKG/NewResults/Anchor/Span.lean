module

public import TFIMCKG.NewResults.Anchor.Joint
public import TFIMCKG.NewResults.Reflection.Walk

/-!
# A lifted physical path for the square-torus anchor

Appendix J.8.2, L5307–5310. The walk retains each time coordinate.
Between the two deleted seams there is no vertical spatial wrap,
so its signed vertical displacement is the difference of the row indices.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {w h M : ℕ} {P : CylinderShape w h M}

def verticalStep : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → ℤ
  | .inl (.inr _,_) => 1
  | _ => 0

/-- Signed displacement of a physical walk, including all time steps. -/
inductive PhysicalWalk (P : CylinderShape w h M) :
    GraphFKVertex (CylinderVertex w h) M → GraphFKVertex (CylinderVertex w h) M → ℤ → ℤ → Prop
  | bond (e) (he : P e = true) :
    PhysicalWalk P (graphFKSrc cylinderSrc e) (graphFKDst cylinderDst e)
      (horizontalStep e) (verticalStep e)
  | nil (x) : PhysicalWalk P x x 0 0
  | rev {x y a b} (p : PhysicalWalk P x y a b) : PhysicalWalk P y x (-a) (-b)
  | append {x y z a b c d} (p : PhysicalWalk P x y a b) (q : PhysicalWalk P y z c d) :
    PhysicalWalk P x z (a+c) (b+d)

variable {x y : GraphFKVertex (CylinderVertex w h) M} {a b : ℤ}

theorem PhysicalWalk.trace (p : PhysicalWalk P x y a b) : TraceWalk P x.1 y.1 a b := by
  induction p with
  | bond e he =>
    rcases e with ⟨u | v,t⟩ | v
    · exact .east u ⟨t,he⟩
    · exact .north v ⟨t,he⟩
    · exact .nil _
  | nil => exact .nil _
  | rev _ ih => exact ih.rev
  | append _ _ ih ij => exact ih.append ij

theorem PhysicalWalk.connected (p : PhysicalWalk P x y a b) :
    fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P x y := by
  induction p with
  | bond e he => exact .rel _ _ ⟨e,he,rfl,rfl⟩
  | nil => exact .refl _
  | rev _ ih => exact .symm _ _ ih
  | append _ _ ih ij => exact .trans _ _ _ ih ij

theorem exists_physicalWalk_interior {d : ℕ}
    (hp : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (seamInterior (horizontalRowSeam w h M d) (horizontalRowSeam w h M h) P) x y) :
    ∃ a, PhysicalWalk P x y a ((y.1.2.val : ℤ) - x.1.2.val) := by
  induction hp with
  | rel u v he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    obtain ⟨hn,ht⟩ := seamInterior_eq_true.mp he
    refine ⟨horizontalStep e, ?_⟩
    convert PhysicalWalk.bond e ht using 1
    rcases e with ⟨u | v,t⟩ | z
    · exact sub_self _
    · have hh : v.2.val + 1 ≠ h := fun h => hn (.inr h)
      change ((finRotate _ v.2).val : ℤ) - v.2.val = 1
      rw [finRotate_val_eq_mod,Nat.mod_eq_of_lt (by omega)]
      omega
    · exact sub_self _
  | refl x => rw [sub_self]; exact ⟨_,.nil _⟩
  | symm _ _ _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_, by rw [← neg_sub]; exact p.rev⟩
  | trans _ t _ _ _ ih ij =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := ij
    exact ⟨_, by convert p.append q using 1; omega⟩

private theorem seam_end_row {d : ℕ}
    {e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M}
    (he : e ∈ horizontalRowSeam w h M d)
    (hx : graphFKSrc cylinderSrc e = x ∨ graphFKDst cylinderDst e = x) :
    x.1.2.val + 1 = d ∨ x.1.2.val = d % h := by
  rcases e with ⟨u | v,t⟩ | u
  · exact False.elim he
  · change v.2.val + 1 = d at he
    rcases hx with rfl|rfl
    · exact .inl he
    · exact .inr ((finRotate_val_eq_mod v.2).trans (by rw [he]))
  · exact False.elim he

def PhysicalSpan (r : ℕ) (P : CylinderShape w h M) :=
  ∃ x y a b, PhysicalWalk P x y a b ∧ (r : ℤ) ≤ max |a| |b|

theorem SeamPassage.physicalSpan {d : ℕ} (hd : d < h) (hl : 2*d ≤ h)
    (hp : SeamPassage (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (horizontalRowSeam w h M d) (horizontalRowSeam w h M h) P) :
    PhysicalSpan (d-1) P := by
  obtain ⟨a,ha,b,hb,_,_,x,y,hx,hy,hp⟩ := hp
  obtain ⟨l,p⟩ := exists_physicalWalk_interior hp
  refine ⟨x,y,l,_,p,le_trans ?_ (le_max_right _ _)⟩
  have hu := seam_end_row ha hx
  have hv := seam_end_row hb hy
  rw [Nat.mod_eq_of_lt hd] at hu
  rw [Nat.mod_self] at hv
  rw [le_abs]
  omega

/-- Equation (J.34) with ε = 1/A. The law first samples P, then tosses
the independent FK augmentation coins. Neither the path nor the event
requires conditioning the FK law on a preselected witness. -/
theorem critical_square_anchor_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (δ : ℝ) (A : ℕ), 0 < δ ∧ 5 ≤ A ∧ ∀ L : ℕ, A ≤ L → ∀ᶠ M in atTop,
      let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
      let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
      let J := graphFKCoupling (V := CylinderVertex L L) M (cylinderCoupling (w := L) (h := L) K K K) g
      δ ≤ augmentedParityMass s t J (fun P U =>
        PhysicalSpan (L/A-1) P ∧ FlatBoth s t (transverseSwap L L M) (horizontalSwap L L M) U) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨δ,A,hδ,hA,ha⟩ := critical_flat_passage_of_inputs hBG g hg
  refine ⟨δ,A,hδ,hA,fun L hL => ?_⟩
  have hd : L/A < L := Nat.div_lt_self (by omega) (by omega)
  have hl : 2*(L/A) ≤ L := (Nat.mul_le_mul_right _ (show 2 ≤ A by omega)).trans (Nat.mul_div_le L A)
  filter_upwards [ha L hL] with M hm
  intro s t J
  have hJ : 0 ≤ J := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  exact hm.trans (augmentedParityMass_mono s t hJ fun _ _ h => ⟨h.1.physicalSpan hd hl,h.2⟩)

end TFIMCKG
