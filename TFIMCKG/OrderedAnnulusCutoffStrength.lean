module
public import TFIMCKG.OrderedAnnulusLocalMask

/-! Strengths in every retained physical patch are unchanged, but
strengths outside its footprint may be zero. This allows use on
the exact free graph of the trial's actual variables. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusEdgeCore {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (e : OrderedSquareMeshEdge j M) : Prop :=
  let a := graphFKSrc orderedRectBondSrc e
  let b := graphFKDst orderedRectBondDst e
  (orderedAnnulusInset j w (a.1.1.val,a.1.2.val) ∧
    orderedAnnulusInset j w (b.1.1.val,b.1.2.val)) ∧ Z a.1 ∧ Z b.1

def orderedAnnulusFreshRead {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) : Finset (OrderedSquareMeshEdge j M) :=
  Finset.univ.filter fun e => orderedAnnulusEdgeCore w Z e ∨ e ∈ add

theorem orderedAnnulusFreshRead_mem {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (e : OrderedSquareMeshEdge j M) :
    e ∈ orderedAnnulusFreshRead w Z add ↔ orderedAnnulusEdgeCore w Z e ∨ e ∈ add := by
  simp [orderedAnnulusFreshRead]

structure OrderedAnnulusCutoff (j M w : ℕ) (K g : ℝ) where
  carrier : OrderedRectSite (2*j) (2*j) → Prop
  add : Finset (OrderedSquareMeshEdge j M)
  weight : OrderedSquareMeshEdge j M → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  agree : ∀ e : OrderedSquareMeshEdge j M,
    orderedAnnulusEdgeCore w carrier e ∨ e ∈ add →
    weight e = graphFKCoupling M (fun _ => K) g e

def orderedAnnulusCutoffSum {j M w : ℕ} {K g : ℝ} {G : Type*}
    (c : OrderedAnnulusCutoff j M w K g) (e : G → ℝ) : OrderedSquareMeshEdge j M ⊕ G → ℝ :=
  Sum.elim c.weight e

def orderedAnnulusCutoff_pruned {j M : ℕ} {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) : OrderedAnnulusCutoff j M w K g where
  carrier := Z
  add := add
  weight e := if orderedAnnulusEdgeCore w Z e ∨ e ∈ add then
    graphFKCoupling M (fun _ => K) g e else 0
  nonneg e := by
    split
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact le_rfl
  agree e he := by simp [he]

end TFIMCKG
