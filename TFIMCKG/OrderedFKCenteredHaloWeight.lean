module
public import TFIMCKG.OrderedFKCenteredHaloChart
public import TFIMCKG.OrderedGhostContinuum

/-! The collapsed literal shell mesh is isomorphic to the permanent
ghost mesh with the original interior and crossing bonds. This
identifies exact retained mesh weights, before any continuum limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedCenteredHaloMeshPins (r R M : ℕ) : Set (GraphFKVertex (Site (2*R+1)) M) :=
  Prod.fst ⁻¹' orderedCenteredHaloPinned r R

theorem orderedCenteredHaloMeshPins_nonempty {r R : ℕ} (h : r<R) (M : ℕ) :
    (orderedCenteredHaloMeshPins r R M).Nonempty := by
  obtain ⟨x,hx⟩ := orderedCenteredHaloPinned_nonempty h
  exact ⟨(x,0),hx⟩

theorem orderedCenteredHaloMesh_inside_nonPin {r R : ℕ} (h : r<R) {M : ℕ}
    (x : Site (2*r+1)) (t : Fin (M+1)) :
    (orderedCenteredDLRVertexEquiv h (.inl x),t)∉orderedCenteredHaloMeshPins r R M := by
  intro hi
  have hh := (orderedCenteredHaloMeshProjection_hit_iff h _).mpr hi
  rw [orderedCenteredHaloMeshProjection_inside h x t] at hh
  cases hh

def orderedCenteredHaloMeshIso {r R : ℕ} (h : r<R) (M : ℕ) :
    OrderedWireQuotientVertex (orderedCenteredHaloMeshPins r R M) ≃
      GhostTrotterVertex (Site (2*r+1)) M where
  toFun := Sum.elim (fun z=>orderedCenteredHaloMeshProjection h z.val) (fun _=>.inr ())
  invFun := fun
    | .inl (x,t)=>.inl ⟨(orderedCenteredDLRVertexEquiv h (.inl x),t),
        orderedCenteredHaloMesh_inside_nonPin h x t⟩
    | .inr _=>.inr ()
  left_inv := by
    rintro (⟨⟨x,t⟩,hx⟩|⟨⟩)
    · obtain ⟨(z|z),rfl⟩ := (orderedCenteredDLRVertexEquiv h).surjective x
      · simp only [Sum.elim_inl,orderedCenteredHaloMeshProjection_inside]
      · exact (hx z.property).elim
    · rfl
  right_inv := by
    rintro (⟨x,t⟩|⟨⟩)
    · simp only [Sum.elim_inl,orderedCenteredHaloMeshProjection_inside]
    · rfl

theorem orderedCenteredHaloMeshIso_collapse {r R : ℕ} (h : r<R) (M : ℕ)
    (z : GraphFKVertex (Site (2*R+1)) M) :
    orderedCenteredHaloMeshIso h M (orderedWireCollapse (orderedCenteredHaloMeshPins r R M) z) =
      orderedCenteredHaloMeshProjection h z := by
  by_cases hz : z∈orderedCenteredHaloMeshPins r R M
  · have hp := (orderedCenteredHaloMeshProjection_hit_iff h z).mpr hz
    simp [orderedWireCollapse,hz,orderedCenteredHaloMeshIso,hp]
  · simp [orderedWireCollapse,hz,orderedCenteredHaloMeshIso]

/-- Pointwise identity of the exact retained pinned graph weight, with
all retained edge bits held fixed, not merely a connection mean. -/
theorem orderedCenteredHaloMesh_retained_weight {r R : ℕ} (h : r<R) (M : ℕ) (K g : ℝ)
    (P : Finset (GraphFKVertex (Site (2*R+1)) M))
    (hP : (P:Set (GraphFKVertex (Site (2*R+1)) M))=orderedCenteredHaloMeshPins r R M)
    (a : OrderedCenteredHaloMeshKept r M→Bool) :
    let e := orderedCenteredHaloMeshEdgeClass h M
    fkPinnedBondWeight (graphFKSrc orderedRectBondSrc∘e∘Sum.inl)
      (graphFKDst orderedRectBondDst∘e∘Sum.inl) P ∅
      (graphFKCoupling M (fun _=>K) g∘e∘Sum.inl) true a =
      ghostPermanentPlusWeight M orderedRectBondSrc orderedRectBondDst (criticalExitInner r)
        (fun _=>K) (fun _=>K) g a := by
  dsimp only
  let p := orderedCenteredHaloMeshPins r R M
  let e := orderedCenteredHaloMeshEdgeClass h M
  let s := graphFKSrc orderedRectBondSrc∘e∘Sum.inl
  let d := graphFKDst orderedRectBondDst∘e∘Sum.inl
  let k := graphFKCoupling M (fun _=>K) g∘e∘Sum.inl
  let c := orderedWireCollapse p
  let u := ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r)
  let v := ghostTrotterDst (n:=M) (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let j := ghostTrotterStrength (V:=Site (2*r+1)) (E:=OrderedCenteredHaloInterior r) M (fun _=>K) g (fun _ : CriticalSquareExit r=>K)
  let eV := orderedCenteredHaloMeshIso h M
  let _ : Fintype (OrderedWireQuotientVertex p) := Fintype.ofFinite _
  have hI : orderedIncidenceIso eV (Equiv.refl _) (c∘s) (c∘d) u v := by
    intro z
    dsimp only [Function.comp_apply,Equiv.refl_apply]
    have hs : eV (c (s z))=orderedCenteredHaloMeshProjection h (s z) :=
      orderedCenteredHaloMeshIso_collapse h M (s z)
    have hd : eV (c (d z))=orderedCenteredHaloMeshProjection h (d z) :=
      orderedCenteredHaloMeshIso_collapse h M (d z)
    rw [hs,hd]
    exact orderedCenteredHaloMesh_retained_incidence h M z
  have hJ (z : OrderedCenteredHaloMeshKept r M) : k z=j z :=
    orderedCenteredHaloMesh_retained_strength h M K g z
  have hIso := orderedFKBondMarginal_iso (ee:=Equiv.refl _) hI k j hJ a a (fun _=>rfl)
  have hNative : fkFreeBondMarginal u v j a=
      2*ghostPermanentPlusWeight M orderedRectBondSrc orderedRectBondDst (criticalExitInner r)
        (fun _=>K) (fun _=>K) g a :=
    ghostPermanent_fkFree_eq_twice_plus M orderedRectBondSrc orderedRectBondDst (criticalExitInner r) _ _ g a
  rw [hNative] at hIso
  have hW : fkFreeBondMarginal (c∘s) (c∘d) k a =
      2*((2:ℝ)^Nat.card (fkUnpinnedCluster s d a p)*fkBondWeight k a) := by
    unfold fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters,←Nat.card_eq_fintype_card,
      orderedWireCollapse_fugacityFactor s d a p (orderedCenteredHaloMeshPins_nonempty h M)]
    ring
  have hPW : fkPinnedBondWeight s d P ∅ k true a =
      (2:ℝ)^Nat.card (fkUnpinnedCluster s d a p)*fkBondWeight k a := by
    rw [fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty,hP]
  rw [hW,←hPW] at hIso
  change fkPinnedBondWeight s d P ∅ k true a = _
  linarith only [hIso]

end TFIMCKG
