module

public import TFIMCKG.NewResults.Glue.Refresh
public import TFIMCKG.NewResults.Walls.Forward
public import TFIMCKG.OrderedFiniteContourCost
import TFIMCKG.OrderedFKFaceContacts

/-!
# Uniform cost of refreshing one physical rod

Appendix J.7.4, p. 133 L5252–5258. Retain the open indicators of C
throughout. After fixing the exterior and those indicators we can close
all unwanted incident bridges and open every time bond at the chosen
site. The sequential FK bounds need no independence of the tested edges.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R) (z : R)
  (C : Set (E × Fin (M+1)))

-- Closing only these cells leaves the prescribed open bridges untouched.
private def discardedCells [Fintype E] : Finset (GraphFKEdge R E M) :=
  (orderedMeshIncidentCells s d M {z}).filter fun e => ∀ j ∈ C, e ≠ .inl j

private theorem mem_discardedCells [Fintype E] (e : GraphFKEdge R E M) :
    e ∈ discardedCells s d z C ↔
      ∃ j, e = .inl j ∧ (s j.1 = z ∨ d j.1 = z) ∧ j ∉ C := by
  constructor
  · intro he
    obtain ⟨hi,hc⟩ := mem_filter.mp he
    obtain ⟨a,ha,ht⟩ := mem_biUnion.mp hi
    obtain ⟨t,_,rfl⟩ := mem_map.mp ht
    refine ⟨(a,t),rfl,?_,fun hj => hc (a,t) hj rfl⟩
    simpa only [mem_singleton] using (mem_filter.mp ha).2
  rintro ⟨⟨a,t⟩,rfl,ha,hc⟩
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_map.mpr ⟨t,mem_univ _,rfl⟩⟩,?_⟩
  · simpa only [mem_singleton] using ha
  exact fun j hj he => hc ((Sum.inl.inj he).symm ▸ hj)

-- Enlarge the input event until it no longer inspects any cell we force.
private def refreshInput (Q : (GraphFKEdge R E M → Bool) → Prop)
    (U : GraphFKEdge R E M → Bool) :=
  (∀ j ∈ C, U (.inl j) = true) ∧ Q (refreshRod s d z C U)

private theorem refreshInput_fresh (Q : (GraphFKEdge R E M → Bool) → Prop)
    (e : GraphFKEdge R E M)
    (h : (∃ j, e = .inl j ∧ (s j.1 = z ∨ d j.1 = z) ∧ j ∉ C) ∨
      ∃ t, e = .inr (z,t)) :
    orderedFKDoesNotRead (refreshInput s d z C Q) e := by
  let _ : DecidableEq (GraphFKEdge R E M) := fun a b => Classical.propDecidable (a = b)
  intro U b
  have he : ∀ j : E × Fin (M+1), (.inl j : GraphFKEdge R E M) = e →
      (s j.1 = z ∨ d j.1 = z) ∧ j ∉ C := by
    rintro j rfl
    rcases h with ⟨k,he,hk⟩ | ⟨t,he⟩
    · exact Sum.inl.inj he ▸ hk
    cases he
  have ht : ∀ a t, (.inr (a,t) : GraphFKEdge R E M) = e → a = z := by
    rintro a t rfl
    rcases h with ⟨k,he,_⟩ | ⟨t',he⟩
    · cases he
    exact congrArg Prod.fst (Sum.inr.inj he)
  unfold refreshInput
  refine and_congr (forall_congr' fun j => forall_congr' fun hj => ?_) ?_
  · rw [Function.update_of_ne (fun h' => (he j h').2 hj)]
  refine iff_of_eq (congrArg Q (refreshRod_congr s d z C ?_ ?_))
  · exact fun j hs hd => Function.update_of_ne (fun h' => (he j h').1.elim hs hd) _ _
  exact fun a t ha => Function.update_of_ne (fun h' => ha (ht a t h')) _ _

private theorem refreshInput_output [Fintype E] (Q : (GraphFKEdge R E M → Bool) → Prop)
    (U : GraphFKEdge R E M → Bool)
    (h : (refreshInput s d z C Q U ∧ orderedFKAllValue (discardedCells s d z C) false U) ∧
      orderedMeshClearColumn U z) : Q U := by
  have he : refreshRod s d z C U = U := by
    funext e
    rcases e with j | ⟨a,t⟩
    · rw [refreshRod_inl]
      split
      next hj =>
        by_cases hc : j ∈ C
        · exact (decide_eq_true hc).trans (h.1.1.1 j hc).symm
        exact (decide_eq_false hc).trans
          (h.1.2 _ ((mem_discardedCells s d z C _).mpr ⟨j,rfl,hj,hc⟩)).symm
      rfl
    rw [refreshRod_inr]
    split
    next ha => subst a; exact (h.2 t).symm
    rfl
  exact he ▸ h.1.1.2

variable [Fintype R] [Fintype E] {J : E → ℝ} {K g : ℝ}

/-- The cost is uniform in the mesh, the exterior data and the retained set.
The input may inspect every edge, including all the ones being changed. -/
theorem refreshRod_energy (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : (∑ e with s e = z ∨ d e = z, J e) ≤ 4*K)
    (P Q : (GraphFKEdge R E M → Bool) → Prop)
    (h : ∀ U, P U → (∀ j ∈ C, U (.inl j) = true) ∧ Q (refreshRod s d z C U)) :
    let μ := fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    Real.exp (-8*K-2*g) * orderedMeasuredEventMass μ P ≤ orderedMeasuredEventMass μ Q := by
  let L := graphFKCoupling (V := R) M J g
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) L
  let S := discardedCells s d z C
  let A := refreshInput s d z C Q
  let B := fun U => A U ∧ orderedFKAllValue S false U
  have hL : 0 ≤ L := graphFKCoupling_nonneg M J g hg hJ
  have hsum : ∑ e ∈ S, L e ≤ 4*K := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show S ⊆ orderedMeshIncidentCells s d M {z} from filter_subset _ _)
      (fun e _ _ => hL e)) ?_
    unfold L
    rw [orderedMeshIncidentCells_sum]
    simpa only [mem_singleton] using hz
  have hA : ∀ e ∈ S, orderedFKDoesNotRead A e :=
    fun e he => refreshInput_fresh s d z C Q e (.inl ((mem_discardedCells s d z C e).mp he))
  have hB : ∀ e ∈ orderedMeshTimeCells M E z, orderedFKDoesNotRead B e := by
    intro e he
    obtain ⟨t,_,rfl⟩ := mem_map.mp he
    refine orderedFKDoesNotRead_and _ (refreshInput_fresh s d z C Q _ (.inr ⟨t,rfl⟩))
      (orderedFKDoesNotRead_allValue S false _ ?_)
    intro hmem
    obtain ⟨j,he,_⟩ := (mem_discardedCells s d z C _).mp hmem
    cases he
  have hclose : Real.exp (-8*K) * mass P ≤ mass B := by
    refine le_trans ?_ (orderedFKEventMass_allClosed_bounds
      (graphFKSrc s) (graphFKDst d) L hL A S hA).1
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hsum]))
      (orderedFKEventMass_mono _ _ _ hL h)
      (orderedFKEventMass_nonneg _ _ _ hL P) (Real.exp_pos _).le
  have hopen := orderedFKMeshClearColumn_trial M s d J g hJ hg z B hB
  intro μ
  have he (F) : orderedMeasuredEventMass μ F = mass F := by
    unfold mass orderedFKEventMass
    rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (GraphFKEdge R E M))]
    rfl
  rw [he P, he Q, show -8*K-2*g = -2*g + -8*K by ring, Real.exp_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hclose (Real.exp_pos _).le).trans
    (hopen.trans (orderedFKEventMass_mono _ _ _ hL (refreshInput_output s d z C Q)))

/-- Each site has at most two outgoing and two incoming edge labels,
including when an axis is short enough for some of them to coincide. -/
theorem cylinderCoupling_incident_le {w h : ℕ} (hK : 0 ≤ K) (z : CylinderVertex w h) :
    (∑ e with cylinderSrc e = z ∨ cylinderDst e = z, cylinderCoupling K K K e) ≤ 4*K := by
  let S := univ.filter fun e => cylinderSrc e = z ∨ cylinderDst e = z
  have hc : S.card ≤ 4 := by
    refine (card_le_card (show S ⊆
      ({.inl z, .inr z, .inl ((finRotate w).symm z.1,z.2), .inr (z.1,(finRotate h).symm z.2)}
        : Finset (CylinderEdge w h)) from ?_)).trans card_le_four
    rintro (⟨i,j⟩ | ⟨i,j⟩) he
    · rcases (mem_filter.mp he).2 with hs | hd
      · change (i,j) = z at hs
        subst z
        simp
      change (finRotate w i,j) = z at hd
      subst z
      simp only [mem_insert, mem_singleton, Equiv.symm_apply_apply, true_or, or_true]
    rcases (mem_filter.mp he).2 with hs | hd
    · change (i,j) = z at hs
      subst z
      simp
    change (i,finRotate h j) = z at hd
    subst z
    simp only [mem_insert, mem_singleton, Equiv.symm_apply_apply, or_true]
  have he (e : CylinderEdge w h) : cylinderCoupling K K K e = K := by
    rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [cylinderCoupling, axialCoupling]
  simp only [he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK

/-- Specialization to the periodic mesh with its concrete equality tests. -/
theorem refreshRod_energy_cylinder {w h : ℕ} (hK : 0 ≤ K) (hg : 0 < g)
    (z : CylinderVertex w h) (C : Set (CylinderEdge w h × Fin (M+1)))
    (P Q : (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool) → Prop)
    (hs : ∀ V, P V → (∀ j ∈ C, V (.inl j) = true) ∧
      Q (refreshRod cylinderSrc cylinderDst z C V)) :
    let μ := fkFreeBondMarginal (graphFKSrc (M := M) (cylinderSrc (w := w) (h := h)))
      (graphFKDst cylinderDst) (graphFKCoupling M (cylinderCoupling K K K) g)
    Real.exp (-8*K-2*g) * orderedMeasuredEventMass μ P ≤ orderedMeasuredEventMass μ Q := by
  have he := refreshRod_energy cylinderSrc cylinderDst z C (J := cylinderCoupling K K K)
    (K := K) (cylinderCoupling_nonneg hK hK hK) hg
  rw [Subsingleton.elim (fun a b : CylinderVertex w h => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (CylinderVertex w h)),
    Subsingleton.elim (fun a b : CylinderEdge w h => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (CylinderEdge w h))] at he
  refine he ?_ P Q hs
  refine le_trans (le_of_eq ?_) (cylinderCoupling_incident_le hK z)
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter]

end TFIMCKG
