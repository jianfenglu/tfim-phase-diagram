module
public import TFIMCKG.OrderedFKWireCollapse
public import TFIMCKG.OrderedGhostContinuum

/-! All retained mesh tags have the exact wired marginal after dummy
ghost temporal edges are removed. This is a whole finite tag law,
not only a two-point equality. The product factor carrying dummy
bits has total mass one. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E H : Type} [Fintype V] [Fintype E] [Fintype H]

theorem orderedWiredGhostMesh_retained_weight
    (M : ℕ) (s d : E→V) (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ)
    (F : (GhostTrotterEdge V E H M→Bool)→ℝ) :
    (∑ w : GhostExtraMeshEdge V E H M→Bool,
      fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
        (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
        (graphFKCoupling M (Sum.elim J B) g) true w*
        F ((ghostExtraMeshBitsEquiv (V:=V) (E:=E) (H:=H) M).symm w).1) =
    ∑ a : GhostTrotterEdge V E H M→Bool,ghostPermanentPlusWeight M s d h J B g a*F a := by
  let e := ghostExtraMeshBitsEquiv (V:=V) (E:=E) (H:=H) M
  let W (w : GhostExtraMeshEdge V E H M→Bool) :=
    fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
      (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
      (graphFKCoupling M (Sum.elim J B) g) true w
  let G (a : GhostTrotterEdge V E H M→Bool) := ghostPermanentPlusWeight M s d h J B g a
  let D (b : Fin (M+1)→Bool) := bernoulliProductMass (fun _=>ghostExtraDummyProbability M g) b
  change (∑ w,W w*F (e.symm w).1)=∑ a,G a*F a
  rw [←Equiv.sum_comp e (fun w=>W w*F (e.symm w).1)]
  have hFactor (z : (GhostTrotterEdge V E H M→Bool)×(Fin (M+1)→Bool)) :
      W (e z)*F (e.symm (e z)).1=(G z.1*F z.1)*D z.2 := by
    rw [Equiv.symm_apply_apply]
    have hx : W (e z)=G z.1*D z.2 :=
      ghostExtra_fkPinned_factor M s d h J B g z.1 z.2
    rw [hx]
    ring
  simp_rw [hFactor]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ y,G a*F a*D y)=G a*F a
  rw [←Finset.mul_sum]
  have hD : ∑ b,D b=1 := by
    convert bernoulliProduct_totalMass (fun _ : Fin (M+1)=>ghostExtraDummyProbability M g) using 1
    exact Finset.sum_congr (by ext a; simp) (fun _ _=>rfl)
  rw [hD,mul_one]

theorem orderedWiredGhostMesh_retained_normalized
    (M : ℕ) (s d : E→V) (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ)
    (F : (GhostTrotterEdge V E H M→Bool)→ℝ) :
    ((∑ w : GhostExtraMeshEdge V E H M→Bool,
      fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
        (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
        (graphFKCoupling M (Sum.elim J B) g) true w*
        F ((ghostExtraMeshBitsEquiv (V:=V) (E:=E) (H:=H) M).symm w).1) /
      ∑ w, fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d))
        (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
        (graphFKCoupling M (Sum.elim J B) g) true w) =
      (∑ a,ghostPermanentPlusWeight M s d h J B g a*F a)/(∑ a,ghostPermanentPlusWeight M s d h J B g a) := by
  have hZ := orderedWiredGhostMesh_retained_weight M s d h J B g (fun _=>1)
  simp only [mul_one] at hZ
  rw [orderedWiredGhostMesh_retained_weight M s d h J B g F,hZ]

end TFIMCKG
