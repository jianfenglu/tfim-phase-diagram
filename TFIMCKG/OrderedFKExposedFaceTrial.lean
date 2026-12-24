module
public import TFIMCKG.OrderedFKMeshCorridorRates
public import TFIMCKG.OrderedActualCircleCorridor

/-! One exposed-face corridor is a uniform conditional trial in the
actual mesh FK law. Its successful outcome joins the original
exposed cluster to a death-free time-zero spin on the exposed face. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 750000

variable {V E : Type*} [Fintype V] [Fintype E]

def orderedMeshCorridorSupport (M : ℕ) (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) : Finset (GraphFKEdge V E M) :=
  (S.disjSum F).biUnion fun z => match z with
    | .inl v => orderedMeshTimeCells M E v
    | .inr e => orderedMeshBridgeCells M V e (I e)

def orderedMeshCorridorSuccess {M : ℕ} (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) (w : GraphFKEdge V E M → Bool) : Prop :=
  (∀ v ∈ S, orderedMeshClearColumn w v) ∧ (∀ e ∈ F, orderedMeshBridgeIn w e (I e))

def orderedMeshCorridorRate (M : ℕ) (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) (J : E → ℝ) (g : ℝ) : ℝ :=
  Real.exp (-2*g*(S.card:ℝ)) *
    ∏ e ∈ F, (1-Real.exp (-(J e*(((I e).card:ℝ)/((M:ℝ)+1)))))

omit [Fintype V] [Fintype E] in
theorem orderedMeshCorridorSupport_disjoint (M : ℕ) (I : E → Finset (Fin (M+1)))
    {u v : V ⊕ E} (h : u ≠ v) :
    Disjoint (match u with | .inl x => orderedMeshTimeCells M E x
                           | .inr e => orderedMeshBridgeCells M V e (I e))
      (match v with | .inl x => orderedMeshTimeCells M E x
                    | .inr e => orderedMeshBridgeCells M V e (I e)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hu hv
  cases u with
  | inl u =>
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hu
    cases v with
    | inl v =>
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      have he : (u,i) = (v,j) := Sum.inr.inj (hi.trans hj.symm)
      exact h (congrArg Sum.inl (congrArg Prod.fst he))
    | inr v =>
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      exact Sum.inr_ne_inl (hi.trans hj.symm)
  | inr u =>
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hu
    cases v with
    | inl v =>
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      exact Sum.inl_ne_inr (hi.trans hj.symm)
    | inr v =>
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      have he : (u,i) = (v,j) := Sum.inl.inj (hi.trans hj.symm)
      exact h (congrArg Sum.inr (congrArg Prod.fst he))

theorem orderedMeshCorridor_success_trial (M : ℕ) (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) :
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshCorridorSupport M S F I) (orderedMeshCorridorSuccess S F I)
      (orderedMeshCorridorRate M S F I J g) := by
  classical
  let D : Finset (V ⊕ E) := S.disjSum F
  let T (z : V ⊕ E) := match z with
    | .inl v => orderedMeshTimeCells M E v
    | .inr e => orderedMeshBridgeCells M V e (I e)
  let P (z : V ⊕ E) (w : GraphFKEdge V E M → Bool) : Prop := match z with
    | .inl v => orderedMeshClearColumn w v
    | .inr e => orderedMeshBridgeIn w e (I e)
  let p (z : V ⊕ E) : ℝ := match z with
    | .inl _ => Real.exp (-2*g)
    | .inr e => 1-Real.exp (-(J e * (((I e).card:ℝ)/((M:ℝ)+1))))
  have hP (z) : orderedFKEventSupport (T z) (P z) := by
    cases z with
    | inl x =>
      intro e he a b
      exact (orderedMeshTimeCells_char _ x _).symm.trans
        (((orderedFKEventSupport_allValue (T (.inl x)) true) e he a b).trans
          (orderedMeshTimeCells_char _ x _))
    | inr x =>
      intro e he a b
      exact (orderedMeshBridgeCells_char _ x (I x) _).symm.trans
        (((orderedFKEventSupport_someOpen (T (.inr x))) e he a b).trans
          (orderedMeshBridgeCells_char _ x (I x) _))
  have hp (z) : 0 ≤ p z := by
    rcases z with v|e
    · exact (Real.exp_pos _).le
    · change 0 ≤ 1 - Real.exp (-(J e * (((I e).card:ℝ)/((M:ℝ)+1))))
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [hJ e])))
  have hTrial (z) : orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (T z) (P z) (p z) := by
    rcases z with v|e
    · exact orderedFKMeshClearColumn_trial M s d J g hJ hg v
    · exact orderedFKMeshBridgeIn_trial M s d J g hJ hg e (I e)
  intro A hA
  have hRead (z) (hz : z ∈ D) (e) (he : e ∈ T z) : orderedFKDoesNotRead A e :=
    hA e (Finset.mem_biUnion.mpr ⟨z,hz,he⟩)
  have h := orderedFKDisjointTrials_all_ge (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    A D T P p hRead (fun i _ j _ hij => by
      rcases i with (i|i) <;> rcases j with (j|j) <;>
        exact orderedMeshCorridorSupport_disjoint M I hij)
    (fun z _ => hP z) (fun z _ => hp z) (fun z _ => hTrial z)
  have hRate : (∏ z ∈ D, p z) = orderedMeshCorridorRate M S F I J g := by
    unfold D orderedMeshCorridorRate
    rw [Finset.prod_disjSum]
    change (∏ _z ∈ S, Real.exp (-2*g)) * (∏ e ∈ F, (1-Real.exp (-(J e*(((I e).card:ℝ)/((M:ℝ)+1)))))) = _
    rw [← Real.exp_sum]
    simp only [Finset.sum_const,nsmul_eq_mul]
    congr 2
    ring
  rw [hRate] at h
  apply h.trans_eq
  apply orderedFKEventMass_congr
  intro w
  have hc : (∀ z ∈ D, P z w) ↔ orderedMeshCorridorSuccess S F I w := by
    constructor
    · intro h
      exact ⟨fun v hv => h (.inl v) (by simp [D,hv]),fun e he => h (.inr e) (by simp [D,he])⟩
    · rintro ⟨hS,hF⟩ (v|e) hz
      · exact hS v (by simpa [D] using hz)
      · exact hF e (by simpa [D] using hz)
  exact (Iff.rfl : A w ↔ A w).and hc

/-- The actual physical spin at time zero joins the previously
exposed component whenever the corridor trial succeeds. The
conditioning event need only avoid the fresh support. -/
theorem orderedFKMeshExposedFace_trial {M k : ℕ} (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (S : Finset V) (F : Finset E) (I : E → Finset (Fin (M+1))) (mask : E → Bool)
    (site : ℕ → V) (ed : ℕ → E)
    (hS : ∀ j ≤ k, site j ∈ S) (hF : ∀ j < k, ed j ∈ F)
    (hE : ∀ j < k, (s (ed j) = site j ∧ d (ed j) = site (j+1)) ∨
      (s (ed j) = site (j+1) ∧ d (ed j) = site j))
    (hMask : ∀ e ∈ F, mask e = true)
    (entry : E) (he : entry ∈ F) (x : V) (y : GraphFKVertex V M)
    (hEntry : (s entry = site k ∧ d entry = x) ∨ (s entry = x ∧ d entry = site k))
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ e ∈ orderedMeshCorridorSupport M S F I, orderedFKDoesNotRead A e)
    (hContact : ∀ w, A w → ∀ t ∈ I entry, fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
      (maskedGraphMesh mask w) (x,t) y) :
    orderedMeshCorridorRate M S F I J g*orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A ≤
      orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ orderedMeshClearColumn w (site 0) ∧
          fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (maskedGraphMesh mask w) (site 0,0) y) := by
  apply (orderedMeshCorridor_success_trial M s d J g hJ hg S F I A hRead).trans
  apply orderedFKEventMass_mono _ _ _ (graphFKCoupling_nonneg M J g hg hJ)
  intro w hw
  have hC j hj : orderedMeshClearColumn (maskedGraphMesh mask w) (site j) := hw.2.1 (site j) (hS j hj)
  have hB (e : E) (he : e ∈ F) : orderedMeshBridgeIn (maskedGraphMesh mask w) e (I e) := by
    obtain ⟨t,ht,ho⟩ := hw.2.2 e he
    exact ⟨t,ht,by simp [maskedGraphMesh,hMask e he,ho]⟩
  exact ⟨hw.1, (orderedMeshExposedCorridor_seam s d (maskedGraphMesh mask w) site ed hC hE
    (fun j hj => by obtain ⟨t,_,h⟩ := hB (ed j) (hF j hj); exact ⟨t,h⟩)
    entry x (I entry) y hEntry (hContact w hw.1) (hB entry he))⟩

end TFIMCKG
