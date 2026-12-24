module
public import TFIMCKG.FieldCutShortSlabRates
/-! Coarse nearest-neighbor bonds from short intact temporal rods and a
spatial bridge. Good-edge events sharing no endpoint use disjoint trials. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem orderedFKEventSupport_and_union {E : Type*} [DecidableEq E] (S T : Finset E)
    (P Q : (E → Bool) → Prop) (hP : orderedFKEventSupport S P)
    (hQ : orderedFKEventSupport T Q) :
    orderedFKEventSupport (S ∪ T) (fun w => P w ∧ Q w) := by
  intro e he
  have hST : e ∉ S ∧ e ∉ T := by simpa only [Finset.mem_union,not_or] using he
  exact orderedFKDoesNotRead_and e (hP e hST.1) (hQ e hST.2)

theorem orderedFKUniformTrial_and_disjoint {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (s d : E → V) (J : E → ℝ) (S T : Finset E) (P Q : (E → Bool) → Prop)
    (hP : orderedFKEventSupport S P) (hST : Disjoint S T) (p q : ℝ) (hq : 0 ≤ q)
    (hpTrial : orderedFKUniformTrial s d J S P p) (hqTrial : orderedFKUniformTrial s d J T Q q) :
    orderedFKUniformTrial s d J (S ∪ T) (fun w => P w ∧ Q w) (q*p) := by
  intro A hA
  have h₁ := hpTrial A (fun e he => hA e (Finset.mem_union_left T he))
  have h₂ := hqTrial (fun w => A w ∧ P w) (fun e he => orderedFKDoesNotRead_and e
    (hA e (Finset.mem_union_right S he))
    (hP e (fun x => Finset.disjoint_left.mp hST x he)))
  have h := (mul_le_mul_of_nonneg_left h₁ hq).trans h₂
  rw [← mul_assoc] at h
  refine h.trans_eq (orderedFKEventMass_congr s d J _ _ (fun w => and_assoc))

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def fieldSlabRodGood {M : ℕ} (m : ℕ) (x : V) (w : GhostTrotterEdge V E H M → Bool) : Prop :=
  orderedFKAllValue (fieldSlabRodCells M m x) true w

def fieldSlabBridgeGood {M : ℕ} (m : ℕ) (e : E) (w : GhostTrotterEdge V E H M → Bool) : Prop :=
  orderedFKSomeOpen (fieldSlabBridgeCells M m e) w

def fieldSlabGhostGood {M : ℕ} (m : ℕ) (e : H) (w : GhostTrotterEdge V E H M → Bool) : Prop :=
  orderedFKSomeOpen (fieldSlabGhostCells M m e) w

def fieldSlabCoarseGood {M : ℕ} (m : ℕ) (s d : E → V) (e : E)
    (w : GhostTrotterEdge V E H M → Bool) : Prop :=
  (fieldSlabRodGood m (s e) w ∧ fieldSlabRodGood m (d e) w) ∧ fieldSlabBridgeGood m e w

def fieldSlabCoarseCells (M m : ℕ) (s d : E → V) (e : E) : Finset (GhostTrotterEdge V E H M) :=
  (fieldSlabRodCells M m (s e) ∪ fieldSlabRodCells M m (d e)) ∪ fieldSlabBridgeCells M m e

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabRod_disjoint (M m : ℕ) {x y : V} (hxy : x ≠ y) :
    Disjoint (fieldSlabRodCells (E:=E) (H:=H) M m x) (fieldSlabRodCells M m y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  exact hxy (congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj (hi.trans hj.symm))))

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabBridge_disjoint (M m : ℕ) {e f : E} (hef : e ≠ f) :
    Disjoint (fieldSlabBridgeCells (V:=V) (H:=H) M m e) (fieldSlabBridgeCells M m f) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  exact hef (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj (hi.trans hj.symm))))

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabRodBridge_disjoint (M m : ℕ) (x : V) (e : E) :
    Disjoint (fieldSlabRodCells (H:=H) M m x) (fieldSlabBridgeCells M m e) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  exact Sum.inr_ne_inl (Sum.inl.inj (hi.trans hj.symm))

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabGhost_disjoint (M m : ℕ) {e f : H} (hef : e ≠ f) :
    Disjoint (fieldSlabGhostCells (V:=V) (E:=E) M m e) (fieldSlabGhostCells M m f) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  exact hef (congrArg Prod.fst (Sum.inr.inj (hi.trans hj.symm)))

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabCoarse_support (M m : ℕ) (s d : E → V) (e : E) :
    orderedFKEventSupport (fieldSlabCoarseCells (H:=H) M m s d e) (fieldSlabCoarseGood m s d e) :=
  orderedFKEventSupport_and_union _ _ _ _
    (orderedFKEventSupport_and_union _ _ _ _
      (orderedFKEventSupport_allValue _ true) (orderedFKEventSupport_allValue _ true))
    (orderedFKEventSupport_someOpen _)

omit [Fintype V] [Fintype E] [Fintype H] in
theorem fieldSlabCoarseGhost_disjoint (M m : ℕ) (s d : E → V) (e : E) (h : H) :
    Disjoint (fieldSlabCoarseCells M m s d e) (fieldSlabGhostCells M m h) := by
  apply Finset.disjoint_left.mpr
  intro z hz hzg
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hzg
  rcases Finset.mem_union.mp hz with hz|hz
  · rcases Finset.mem_union.mp hz with hz|hz <;>
      obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hz <;> exact Sum.inl_ne_inr hu
  · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hz
    exact Sum.inl_ne_inr hu

theorem fieldSlabCoarse_trial (M m : ℕ) (hm : m ≤ M+1)
    (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e)
    (e : E) (hne : s e ≠ d e) :
    let δ := (m:ℝ)/((M:ℝ)+1)
    orderedFKUniformTrial (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
      (fieldSlabCoarseCells M m s d e) (fieldSlabCoarseGood m s d e)
      ((1-Real.exp (-(J e*δ)))*(Real.exp (-2*g*δ)*Real.exp (-2*g*δ))) := by
  intro δ
  have hR₁ := fieldSlabRod_trial M m hm s d h J B g hg hJ hB (s e)
  have hR₂ := fieldSlabRod_trial M m hm s d h J B g hg hJ hB (d e)
  have hRS := orderedFKUniformTrial_and_disjoint _ _ _ _ _ _ _
    (orderedFKEventSupport_allValue _ true) (fieldSlabRod_disjoint M m hne)
    _ _ (Real.exp_pos _).le hR₁ hR₂
  have hS := fieldSlabBridge_trial M m hm s d h J B g hg hJ hB e
  have hD : Disjoint (fieldSlabRodCells M m (s e) ∪ fieldSlabRodCells M m (d e))
      (fieldSlabBridgeCells (H:=H) M m e) :=
    Finset.disjoint_union_left.mpr ⟨fieldSlabRodBridge_disjoint M m (s e) e,
      fieldSlabRodBridge_disjoint M m (d e) e⟩
  have hp : 0 ≤ 1-Real.exp (-(J e*δ)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hJ e) (by dsimp [δ]; positivity))))
  exact orderedFKUniformTrial_and_disjoint _ _ _ _ _ _ _
    (orderedFKEventSupport_and_union _ _ _ _
      (orderedFKEventSupport_allValue _ true) (orderedFKEventSupport_allValue _ true))
    hD _ _ hp hRS hS

end TFIMCKG
