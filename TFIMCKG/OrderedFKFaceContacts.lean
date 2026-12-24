module
public import TFIMCKG.OrderedFKExposedFaceSparse
public import TFIMCKG.OrderedFKMeshCorridorRates

/-! Physical exposed-face contact count and its incident-bridge
deletion inequality. Only spatial bridge cells are deleted; all
temporal bonds and all intrinsic connectivity labels are retained. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
def orderedMeshFaceContacts {M : ℕ} (s d : E → V) (mask : E → Bool)
    (I T : Finset V) (w : GraphFKEdge V E M → Bool) : Finset V :=
  I.filter fun x => ∃ t : Fin (M+1), ∃ y ∈ T, ∃ u : Fin (M+1),
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (maskedGraphMesh mask w) (x,t) (y,u)

omit [Fintype V] in
def orderedMeshIncidentCells (s d : E → V) (M : ℕ) (S : Finset V) : Finset (GraphFKEdge V E M) :=
  (Finset.univ.filter (fun e => s e ∈ S ∨ d e ∈ S)).biUnion
    (fun e => orderedMeshBridgeCells M V e Finset.univ)

omit [Fintype V] [Fintype E] in
theorem orderedMeshFaceContacts_mono {M : ℕ} (s d : E → V) (mask : E → Bool)
    (I T : Finset V) {w w' : GraphFKEdge V E M → Bool} (h : w ≤ w') :
    orderedMeshFaceContacts s d mask I T w ⊆ orderedMeshFaceContacts s d mask I T w' := by
  intro x hx
  obtain ⟨hxI,t,y,hy,u,hconn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxI,t,y,hy,u,fkIntrinsicConnected_mono ?_ hconn⟩
  intro i
  cases i with
  | inl et =>
      by_cases hm : mask et.1 = true
      · simpa [maskedGraphMesh,hm] using h (.inl et)
      · have hh : mask et.1 = false := Bool.eq_false_iff.mpr hm
        simp [maskedGraphMesh,hh]
  | inr xt => exact h (.inr xt)

omit [Fintype V] [Fintype E] in
private theorem orderedMesh_isolated_column {M : ℕ} (s d : E → V) (mask : E → Bool)
    (w : GraphFKEdge V E M → Bool) (x : V)
    (hClose : ∀ e, s e = x ∨ d e = x → ∀ t, w (.inl (e,t)) = false)
    {a b : GraphFKVertex V M}
    (hconn : fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
      (maskedGraphMesh mask w) a b) : (a.1 = x ↔ b.1 = x) := by
  induction hconn with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | rel a b he =>
    obtain ⟨z,ho,rfl,rfl⟩ := he
    rcases z with (⟨e,t⟩|⟨v,t⟩)
    · change (s e = x ↔ d e = x)
      have hab : ¬(s e = x ∨ d e = x) := by
        intro he
        simp [maskedGraphMesh,hClose e he t] at ho
      exact ⟨fun hs => (hab (Or.inl hs)).elim,fun hd => (hab (Or.inr hd)).elim⟩
    · exact Iff.rfl

omit [Fintype V] in
theorem orderedMeshFaceContacts_kill {M : ℕ} (s d : E → V) (mask : E → Bool)
    (I T S : Finset V) (hDisjoint : Disjoint I T)
    (w : GraphFKEdge V E M → Bool)
    (hSub : orderedMeshFaceContacts s d mask I T w ⊆ S)
    (hClose : orderedFKAllValue (orderedMeshIncidentCells s d M S) false w) :
    orderedMeshFaceContacts s d mask I T w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxI,t,y,hy,u,hconn⟩ := Finset.mem_filter.mp hx
  have hIso := orderedMesh_isolated_column s d mask w x (fun e he ti => hClose (.inl (e,ti)) (by
    apply Finset.mem_biUnion.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · rcases he with hs|hd
      · exact Or.inl (hs ▸ hSub hx)
      · exact Or.inr (hd ▸ hSub hx)
    · exact Finset.mem_map.mpr ⟨ti,Finset.mem_univ _,rfl⟩)) hconn
  have hEq : y = x := hIso.mp rfl
  exact (Finset.disjoint_left.mp hDisjoint) hxI (hEq ▸ hy)

/-- Actual finite-mesh sparse-contact bound. This statement permits an
arbitrary fixed intrinsic region by masking spatial bridges. -/
theorem orderedFKMeshFaceContacts_subset_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (mask : E → Bool)
    (I T S : Finset V) (hDisjoint : Disjoint I T) :
    Real.exp (-2*∑ e ∈ orderedMeshIncidentCells s d M S,graphFKCoupling M J g e) *
        orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
          (fun w => orderedMeshFaceContacts s d mask I T w ⊆ S) ≤
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => orderedMeshFaceContacts s d mask I T w = ∅) :=
  orderedFKEventMass_sparseContact _ _ _ (graphFKCoupling_nonneg M J g hg hJ) _
    (by intro w v h; exact orderedMeshFaceContacts_mono s d mask I T h) S (orderedMeshIncidentCells s d M S)
    (orderedMeshFaceContacts_kill s d mask I T S hDisjoint)


omit [Fintype V] in
theorem orderedMeshIncidentCells_sum {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (S : Finset V) :
    ∑ e ∈ orderedMeshIncidentCells s d M S, graphFKCoupling M J g e =
      ∑ e ∈ Finset.univ.filter (fun e => s e ∈ S ∨ d e ∈ S), J e := by
  unfold orderedMeshIncidentCells
  rw [Finset.sum_biUnion (by
    intro e _ f _ h
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hz
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hz'
    exact h (congrArg Prod.fst (Sum.inl.inj (ht.trans hu.symm))))]
  apply Finset.sum_congr rfl
  intro e _
  unfold orderedMeshBridgeCells
  rw [Finset.sum_map]
  change (∑ _t : Fin (M+1), J e / ((M+1:ℕ):ℝ)) = J e
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [Fintype V] in
theorem orderedMeshIncidentCells_sum_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (B : ℝ) (hB : ∀ x,
      ∑ e ∈ Finset.univ.filter (fun e => s e = x ∨ d e = x), J e ≤ B)
    (S : Finset V) :
    ∑ e ∈ orderedMeshIncidentCells s d M S, graphFKCoupling M J g e ≤ B*(S.card:ℝ) := by
  rw [orderedMeshIncidentCells_sum]
  simp only [Finset.sum_filter]
  calc
    _ ≤ ∑ e : E, ∑ x ∈ S, if s e = x ∨ d e = x then J e else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : s e ∈ S ∨ d e ∈ S
      · simp only [ite_eq_left he]
        obtain h|h := he
        · exact (show J e = (if s e = s e ∨ d e = s e then J e else 0) by simp).le.trans
            (Finset.single_le_sum (f := fun x => if s e = x ∨ d e = x then J e else 0)
              (fun x _ => by split <;> simp_all) h)
        · exact (show J e = (if s e = d e ∨ d e = d e then J e else 0) by simp).le.trans
            (Finset.single_le_sum (f := fun x => if s e = x ∨ d e = x then J e else 0)
              (fun x _ => by split <;> simp_all) h)
      · simp only [ite_eq_right he]
        exact Finset.sum_nonneg (fun x _ => by split <;> simp_all)
    _ = ∑ x ∈ S, ∑ e : E, if s e = x ∨ d e = x then J e else 0 := Finset.sum_comm
    _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum (fun x _ => by simpa only [Finset.sum_filter] using hB x)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- The original sparse-contact reduction with the sharp binomial
count of candidate covering sets of size k. The per-site cost is the
sum of incident spatial couplings, not the number of time cells. -/
theorem orderedFKMeshFaceContacts_card_le {M : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (mask : E → Bool)
    (I T : Finset V) (hDisjoint : Disjoint I T) (k : ℕ) (hk : k ≤ I.card)
    (B : ℝ) (hB : ∀ x, ∑ e ∈ Finset.univ.filter (fun e => s e = x ∨ d e = x), J e ≤ B) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => (orderedMeshFaceContacts s d mask I T w).card ≤ k) ≤
      (I.card.choose k:ℝ) * Real.exp (2*B*(k:ℝ)) *
        orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
          (fun w => orderedMeshFaceContacts s d mask I T w = ∅) := by
  classical
  let U := I.powersetCard k
  let J' : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let Contacts := orderedMeshFaceContacts s d mask I T (M := M)
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) J'
  let q := mass (fun w => Contacts w = ∅)
  have hJ' := graphFKCoupling_nonneg M J g hg hJ (V := V)
  have hEach (S) (hS : S ∈ U) :
      mass (fun w => Contacts w ⊆ S) ≤ Real.exp (2*B*(k:ℝ))*q := by
    have hCost := orderedMeshIncidentCells_sum_le (M := M) s d J g hJ B hB S
    have hCard := (Finset.mem_powersetCard.mp hS).2
    have hExp := Real.exp_le_exp.mpr (show -2*B*(k:ℝ) ≤ -2 * ∑ e ∈ orderedMeshIncidentCells s d M S,J' e by
      rw [hCard] at hCost
      dsimp [J']
      linarith only [hCost])
    have hPos := orderedFKEventMass_nonneg (graphFKSrc s) (graphFKDst d) J' hJ' (fun w => Contacts w ⊆ S)
    have h := (mul_le_mul_of_nonneg_right hExp hPos).trans
      (orderedFKMeshFaceContacts_subset_le (M := M) s d J g hJ hg mask I T S hDisjoint)
    have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (2*B*(k:ℝ))).le
    rw [← mul_assoc,← Real.exp_add,show 2*B*(k:ℝ) + -2*B*(k:ℝ) = 0 by ring,Real.exp_zero,one_mul] at he
    exact he
  have hCover : mass (fun w => (Contacts w).card ≤ k) ≤
      ∑ S ∈ U, mass (fun w => Contacts w ⊆ S) := by
    unfold mass orderedFKEventMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    have hpos := fkFreeBondMarginal_nonneg (graphFKSrc s) (graphFKDst d) J' hJ' w
    let val (S : Finset V) : ℝ :=
      @ite ℝ (Contacts w ⊆ S) (Classical.propDecidable _) (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) J' w) 0
    have hv (S : Finset V) : 0 ≤ val S := by unfold val; split <;> simp_all
    by_cases hw : (Contacts w).card ≤ k
    · rw [ite_eq_left hw]
      have hs : Contacts w ⊆ I := Finset.filter_subset _ _
      obtain ⟨S,hSC,hSI,hCard⟩ := Finset.exists_subsuperset_card_eq hs hw hk
      change _ ≤ ∑ S ∈ U, val S
      exact (show fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) J' w = val S
        by simp [val,hSC]).le.trans (Finset.single_le_sum
          (f := val) (fun _ _ => hv _) (Finset.mem_powersetCard.mpr ⟨hSI,hCard⟩ : S ∈ U))
    · rw [ite_eq_right hw]
      change 0 ≤ ∑ S ∈ U, val S
      exact Finset.sum_nonneg (fun _ _ => hv _)
  calc
    _ ≤ ∑ S ∈ U, mass (fun w => Contacts w ⊆ S) := hCover
    _ ≤ ∑ _S ∈ U, Real.exp (2*B*(k:ℝ))*q := Finset.sum_le_sum hEach
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,show U.card = I.card.choose k by
        exact Finset.card_powersetCard _ _]
      simp only [q,mass,J',Contacts,mul_assoc]

end TFIMCKG
