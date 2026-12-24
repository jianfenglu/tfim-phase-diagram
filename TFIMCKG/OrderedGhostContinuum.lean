module
public import TFIMCKG.OrderedLineField
public import TFIMCKG.OrderedGhostBoundary
public import TFIMCKG.CriticalPinnedGhostGraph

/-! The permanent line ghost is the plus-pinned extra column. Its
irrelevant temporal bonds sum to one. The event tests real paths only. -/
@[expose] public noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal
variable {V E H : Type*}

abbrev GhostExtraMeshEdge (V E H : Type*) (M : ℕ) :=
  GraphFKEdge (V ⊕ Unit) (E ⊕ H) M

def ghostExtraMeshEdgeEquiv (V E H : Type*) (M : ℕ) :
    GhostExtraMeshEdge V E H M ≃ GhostTrotterEdge V E H M ⊕ Fin (M+1) where
  toFun e := match e with
    | .inl (.inl i,t) => .inl (.inl (.inl (i,t)))
    | .inl (.inr i,t) => .inl (.inr (i,t))
    | .inr (.inl x,t) => .inl (.inl (.inr (x,t)))
    | .inr (.inr _,t) => .inr t
  invFun e := match e with
    | .inl (.inl (.inl (i,t))) => .inl (.inl i,t)
    | .inl (.inl (.inr (x,t))) => .inr (.inl x,t)
    | .inl (.inr (i,t)) => .inl (.inr i,t)
    | .inr t => .inr (.inr (),t)
  left_inv e := by
    rcases e with ⟨i|i,t⟩|⟨x|⟨⟩,t⟩ <;> rfl
  right_inv e := by
    rcases e with ((⟨i,t⟩|⟨x,t⟩)|⟨i,t⟩)|t <;> rfl

def ghostExtraPhysicalOpen {M : ℕ} (a : GhostExtraMeshEdge V E H M → Bool) :
    GraphFKEdge V E M → Bool :=
  fun e => a ((ghostExtraMeshEdgeEquiv V E H M).symm (.inl (.inl e)))

theorem ghostMeshMaskedColumnCross_iff {M : ℕ} (src dst : E → V) (line : H → V)
    (mask : E → Bool) (A B : V → Prop) (a : GhostExtraMeshEdge V E H M → Bool) :
    meshMaskedColumnCross (ghostFieldGraphSrc src line) (ghostFieldGraphDst dst)
      (Sum.elim mask (fun _ => false)) (Sum.elim A (fun _ => False))
      (Sum.elim B (fun _ => False)) a ↔
    meshMaskedColumnCross src dst mask A B (ghostExtraPhysicalOpen a) := by
  let i (x : GraphFKVertex V M) : GraphFKVertex (V ⊕ Unit) M := (.inl x.1,x.2)
  let r (z : GraphFKVertex (V ⊕ Unit) M) : Option (GraphFKVertex V M) :=
    match z.1 with | .inl x => some (x,z.2) | .inr _ => none
  let S := graphFKSrc (M := M) (ghostFieldGraphSrc src line)
  let T := graphFKDst (M := M) (ghostFieldGraphDst (H := H) dst)
  let u := maskedGraphMesh (Sum.elim mask (fun _ : H => false)) a
  let s := graphFKSrc (M := M) src
  let t := graphFKDst (M := M) dst
  let v := maskedGraphMesh mask (ghostExtraPhysicalOpen a)
  have hf {x y : GraphFKVertex (V ⊕ Unit) M}
      (h : fkIntrinsicConnected S T u x y) :
      (match r x,r y with
      | some x,some y => fkIntrinsicConnected s t v x y
      | none,none => True
      | _,_ => False) := by
    induction h with
    | refl x => cases r x <;> first | trivial | exact Relation.EqvGen.refl _
    | symm x y _ ih =>
      cases hx : r x <;> cases hy : r y <;> simp only [hx,hy] at ih ⊢
      exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ =>
      cases hx : r x <;> cases hy : r y <;> cases hz : r z <;> simp only [hx,hy,hz] at ih₁ ih₂ ⊢
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      rcases e with ⟨j|j,k⟩|⟨j|⟨⟩,k⟩
      · exact Relation.EqvGen.rel _ _ ⟨.inl (j,k),he,rfl,rfl⟩
      · change false = true at he
        contradiction
      · exact Relation.EqvGen.rel _ _ ⟨.inr (j,k),he,rfl,rfl⟩
      · trivial
  have hb {x y : GraphFKVertex V M} (h : fkIntrinsicConnected s t v x y) :
      fkIntrinsicConnected S T u (i x) (i y) := by
    induction h with
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      rcases e with ⟨e,k⟩|⟨x,k⟩
      · exact Relation.EqvGen.rel _ _ ⟨.inl (.inl e,k),he,rfl,rfl⟩
      · exact Relation.EqvGen.rel _ _ ⟨.inr (.inl x,k),he,rfl,rfl⟩
  constructor
  · rintro ⟨⟨x,k⟩,⟨y,j⟩,hx,hy,h⟩
    rcases x with x|x
    · rcases y with y|y
      · exact ⟨(x,k),(y,j),hx,hy,hf h⟩
      · exact False.elim hy
    · exact False.elim hx
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨i x,i y,hx,hy,hb h⟩

variable [Fintype V] [Fintype E] [Fintype H]

def ghostExtraMeshBits {M : ℕ} (a : GhostTrotterEdge V E H M → Bool)
    (b : Fin (M+1) → Bool) : GhostExtraMeshEdge V E H M → Bool :=
  Sum.elim a b ∘ ghostExtraMeshEdgeEquiv V E H M

def ghostExtraDummyProbability (M : ℕ) (g : ℝ) : ℝ :=
  1-Real.exp (-2*trotterTemporalIsing (g/((M+1:ℕ):ℝ)))

theorem ghostExtra_fkJoint_factor (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (z : GhostTrotterVertex V M → Bool)
    (a : GhostTrotterEdge V E H M → Bool) (b : Fin (M+1) → Bool) :
    fkJointWeight (graphFKSrc (ghostFieldGraphSrc s line)) (graphFKDst (ghostFieldGraphDst (H := H) d))
      (graphFKCoupling M (Sum.elim J B) g) (ghostExtraMeshBits a b) (liftGhostTimeConfig z) =
    fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) a z *
      bernoulliProductMass (fun _ => ghostExtraDummyProbability M g) b := by
  let u := graphFKSrc (M := M) (ghostFieldGraphSrc s line)
  let v := graphFKDst (M := M) (ghostFieldGraphDst (H := H) d)
  let U := ghostTrotterSrc (n := M) s line
  let V' := ghostTrotterDst (n := M) (H := H) d
  let Je := graphFKCoupling (V := V ⊕ Unit) M (Sum.elim J B) g
  let Jp := ghostTrotterStrength (V := V) M J g B
  have hc : fkColorCompatible u v (ghostExtraMeshBits a b) (liftGhostTimeConfig z) ↔
      fkColorCompatible U V' a z := by
    constructor
    · intro h e he
      rcases e with ((⟨j,k⟩|⟨x,k⟩)|⟨j,k⟩)
      · exact h (.inl (.inl j,k)) he
      · exact h (.inr (.inl x,k)) he
      · exact h (.inl (.inr j,k)) he
    · intro h e he
      rcases e with ⟨j|j,k⟩|⟨x|⟨⟩,k⟩
      · exact h (.inl (.inl (j,k))) he
      · exact h (.inr (j,k)) he
      · exact h (.inl (.inr (x,k))) he
      · rfl
  change fkJointWeight u v Je (ghostExtraMeshBits a b) (liftGhostTimeConfig z) =
    fkJointWeight U V' Jp a z * _
  unfold fkJointWeight
  rw [hc]
  split_ifs
  · let f : GhostExtraMeshEdge V E H M → ℝ := fun e =>
      if ghostExtraMeshBits a b e then 1-Real.exp (-2*Je e) else Real.exp (-2*Je e)
    let L : GhostTrotterEdge V E H M → ℝ := fun e =>
      if a e then 1-Real.exp (-2*Jp e) else Real.exp (-2*Jp e)
    let R : Fin (M+1) → ℝ := fun t => bernoulliBitMass (ghostExtraDummyProbability M g) (b t)
    change (∏ e, f e) = (∏ e, L e)*(∏ t, R t)
    calc
      _ = ∏ e, Sum.elim L R e := by
        apply Fintype.prod_equiv (ghostExtraMeshEdgeEquiv V E H M)
        rintro (⟨e|e,t⟩|⟨x|⟨⟩,t⟩)
        · rfl
        · cases ha : a (.inr (e,t)) <;>
            simp [f,L,Je,Jp,ghostExtraMeshBits,ghostExtraMeshEdgeEquiv,graphFKCoupling,ghostTrotterStrength,ha]
        · rfl
        · cases hb : b t <;>
            simp [f,R,Je,ghostExtraMeshBits,ghostExtraMeshEdgeEquiv,graphFKCoupling,
              bernoulliBitMass,ghostExtraDummyProbability,hb]
      _ = _ := by simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  · simp

private theorem ghostEvent_sum_subtype {T : Type*} [Fintype T] (P : T → Prop) (f : T → ℝ) :
    (∑ x : T, if P x then f x else 0) = ∑ x : {x // P x}, f x.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f

def ghostPermanentPlusWeight (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (a : GhostTrotterEdge V E H M → Bool) : ℝ :=
  ∑ z : permanentGhostPlus V M,
    fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) a z.1

theorem ghostExtra_fkPinned_factor (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ)
    (a : GhostTrotterEdge V E H M → Bool) (b : Fin (M+1) → Bool) :
    fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s line)) (graphFKDst (ghostFieldGraphDst (H := H) d))
      (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
      (graphFKCoupling M (Sum.elim J B) g) true (ghostExtraMeshBits a b) =
    ghostPermanentPlusWeight M s d line J B g a *
      bernoulliProductMass (fun _ => ghostExtraDummyProbability M g) b := by
  classical
  letI : DecidableEq (GhostTrotterVertex V M) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (GraphFKVertex (V ⊕ Unit) M) := fun a b => Classical.propDecidable (a = b)
  let W := fkJointWeight (graphFKSrc (ghostFieldGraphSrc s line))
    (graphFKDst (ghostFieldGraphDst (H := H) d)) (graphFKCoupling M (Sum.elim J B) g)
      (ghostExtraMeshBits a b)
  let P := fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true
  calc
    _ = ∑ z : extraGraphPinnedPlus V M, W z.1 := by
      unfold fkPinnedBondWeight
      convert ghostEvent_sum_subtype P W using 1
      all_goals apply Finset.sum_congr (by ext a; simp); intro z _; rfl
    _ = _ := by
      unfold ghostPermanentPlusWeight
      rw [Finset.sum_mul]
      have hs := Fintype.sum_equiv (permanentGhostPlusEquiv V M)
        (fun z : permanentGhostPlus V M =>
          fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
            (ghostTrotterStrength M J g B) a z.1 *
          bernoulliProductMass (fun _ => ghostExtraDummyProbability M g) b)
        (fun z : extraGraphPinnedPlus V M => W z.1)
        (fun z => (ghostExtra_fkJoint_factor M s d line J B g z.1 a b).symm)
      convert hs.symm using 1
      all_goals exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)

private theorem ghost_joint_flip_eq {M : ℕ} (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (a : GhostTrotterEdge V E H M → Bool)
    (z : GhostTrotterVertex V M → Bool) :
    fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) a (fun x => !(z x)) =
    fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) a z := by
  have h : fkColorCompatible (ghostTrotterSrc s line) (ghostTrotterDst d) a (fun x => !(z x)) ↔
      fkColorCompatible (ghostTrotterSrc s line) (ghostTrotterDst d) a z := by
    constructor
    · intro h e he
      have hn := congrArg Bool.not (h e he)
      simpa only [Bool.not_not] using hn
    · intro h e he
      exact congrArg Bool.not (h e he)
  simp only [fkJointWeight,h]

theorem ghostPermanent_fkFree_eq_twice_plus (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (a : GhostTrotterEdge V E H M → Bool) :
    fkFreeBondMarginal (ghostTrotterSrc s line) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) a =
    2 * ghostPermanentPlusWeight M s d line J B g a := by
  classical
  letI : DecidableEq (GhostTrotterVertex V M) := fun a b => Classical.propDecidable (a = b)
  let C := GhostTrotterVertex V M → Bool
  let plus (z : C) := z (.inr ()) = true
  let W := fun z : C => fkJointWeight (ghostTrotterSrc s line) (ghostTrotterDst d)
    (ghostTrotterStrength M J g B) a z
  let e : {z : C // ¬plus z} ≃ permanentGhostPlus V M := {
    toFun z := ⟨fun x => !(z.1 x), by
      have h : z.1 (.inr ()) = false := Bool.eq_false_of_ne_true z.2
      simp [h]⟩
    invFun z := ⟨(fun x => !(z.1 x)), by simp [plus,z.2]⟩
    left_inv _ := by simp
    right_inv _ := by simp }
  have hNeg : (∑ z : {z : C // ¬ plus z}, W z.1) = ∑ z : permanentGhostPlus V M, W z.1 := by
    apply Fintype.sum_equiv e
    intro z
    exact (ghost_joint_flip_eq s d line J B g a z.1).symm
  have hs : (∑ z : C, W z) = (∑ z : C, if plus z then W z else 0) +
      (∑ z : C, if ¬plus z then W z else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : plus z <;> simp [h]
  have hsum : (∑ z : C, W z) = 2 * ∑ z : permanentGhostPlus V M, W z.1 := by
    have hp : (∑ z : C, if plus z then W z else 0) = ∑ z : permanentGhostPlus V M, W z.1 := by
      convert ghostEvent_sum_subtype plus W using 1
      all_goals
        apply Finset.sum_congr (by ext a; simp)
        intro z _
        by_cases h : plus z <;> simp [h]
    have hm : (∑ z : C, if ¬plus z then W z else 0) = ∑ z : {z : C // ¬plus z}, W z.1 := by
      convert ghostEvent_sum_subtype (fun z => ¬plus z) W using 1
      all_goals
        apply Finset.sum_congr (by ext a; simp)
        intro z _
        by_cases h : plus z <;> simp [h]
    rw [hs,hp,hm,hNeg]
    ring
  unfold fkFreeBondMarginal ghostPermanentPlusWeight
  convert hsum using 2
  all_goals exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)

omit [Fintype V] [Fintype E] [Fintype H] in
def ghostExtraMeshBitsEquiv (M : ℕ) :
    ((GhostTrotterEdge V E H M → Bool) × (Fin (M+1) → Bool)) ≃
      (GhostExtraMeshEdge V E H M → Bool) where
  toFun a := ghostExtraMeshBits a.1 a.2
  invFun a := (a ∘ (ghostExtraMeshEdgeEquiv V E H M).symm ∘ Sum.inl,
       a ∘ (ghostExtraMeshEdgeEquiv V E H M).symm ∘ Sum.inr)
  left_inv a := by
    ext e <;> simp [ghostExtraMeshBits,Function.comp_def]
  right_inv a := by
    funext e
    unfold ghostExtraMeshBits
    change Sum.elim (a ∘ (ghostExtraMeshEdgeEquiv V E H M).symm ∘ Sum.inl)
      (a ∘ (ghostExtraMeshEdgeEquiv V E H M).symm ∘ Sum.inr) ((ghostExtraMeshEdgeEquiv V E H M) e) = _
    obtain ⟨e,rfl⟩ := (ghostExtraMeshEdgeEquiv V E H M).symm.surjective e
    cases e <;> simp

omit [Fintype V] [Fintype E] [Fintype H] in
theorem ghostExtraPhysicalOpen_sep {M : ℕ} (a : GhostTrotterEdge V E H M → Bool)
    (b : Fin (M+1) → Bool) : ghostExtraPhysicalOpen (ghostExtraMeshBits a b) = a ∘ Sum.inl := by
  funext e
  simp [ghostExtraPhysicalOpen,ghostExtraMeshBits]

private theorem ghostExtra_fkPinned_eventMass (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop) :
    (∑ a : GhostExtraMeshEdge V E H M → Bool,
      if P (ghostExtraPhysicalOpen a) then
        fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s line))
          (graphFKDst (ghostFieldGraphDst (H := H) d)) (graphPinColumns M ∅)
          (graphPinColumns M (extraGraphGhostSet V)) (graphFKCoupling M (Sum.elim J B) g) true a
      else 0) =
    ∑ a : GhostTrotterEdge V E H M → Bool, if P (a ∘ Sum.inl) then
      ghostPermanentPlusWeight M s d line J B g a else 0 := by
  let W (a : GhostExtraMeshEdge V E H M → Bool) :=
    if P (ghostExtraPhysicalOpen a) then
      fkPinnedBondWeight (graphFKSrc (ghostFieldGraphSrc s line))
        (graphFKDst (ghostFieldGraphDst (H := H) d)) (graphPinColumns M ∅)
        (graphPinColumns M (extraGraphGhostSet V)) (graphFKCoupling M (Sum.elim J B) g) true a
    else 0
  let Z (a : GhostTrotterEdge V E H M → Bool) :=
    if P (a ∘ Sum.inl) then ghostPermanentPlusWeight M s d line J B g a else 0
  let Q := fun b : Fin (M+1) → Bool =>
    bernoulliProductMass (fun _ => ghostExtraDummyProbability M g) b
  let e := ghostExtraMeshBitsEquiv (V := V) (E := E) (H := H) M
  have h (x : (GhostTrotterEdge V E H M → Bool) × (Fin (M+1) → Bool)) :
      W (e x) = Z x.1 * Q x.2 := by
    change W (ghostExtraMeshBits x.1 x.2) = _
    unfold W Z Q
    rw [ghostExtraPhysicalOpen_sep]
    by_cases h : P (x.1 ∘ Sum.inl)
    · simp only [h,ite_true]
      exact ghostExtra_fkPinned_factor M s d line J B g x.1 x.2
    · simp [h]
  change (∑ a, W a) = ∑ a, Z a
  rw [← Equiv.sum_comp e W]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change ∑ y, Z a * Q y = Z a
  rw [← Finset.mul_sum]
  have hQ : ∑ b, Q b = 1 := by
    convert bernoulliProduct_totalMass (fun _ : Fin (M+1) => ghostExtraDummyProbability M g) using 1
    exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
  rw [hQ,mul_one]

def ghostLineMeshDirections (M : ℕ) (D : H → ℝ) : H × Fin (M+1) → ℝ :=
  fun e => D e.1 / ((M:ℝ)+1)

theorem ghostLineMeshEvent_eq_pinned (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g t : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop) :
    fkGhostEventProbability
      (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
      (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
      (graphFKCoupling M J g) (ghostLineMeshDirections M D) P t =
    fkPinnedEventProbability (graphFKSrc (ghostFieldGraphSrc s line))
      (graphFKDst (ghostFieldGraphDst d)) (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V))
      (graphFKCoupling M (Sum.elim J (fun h => t*D h)) g)
      (fun a => P (ghostExtraPhysicalOpen a)) := by
  let B := fun h => t*D h
  have hs : Sum.elim (Sum.inl ∘ graphFKSrc (M := M) s)
      (fun e : H × Fin (M+1) => (Sum.inl (line e.1,e.2) : GhostTrotterVertex V M)) =
        ghostTrotterSrc s line := by funext e; cases e <;> rfl
  have hd : Sum.elim (Sum.inl ∘ graphFKDst (M := M) d)
      (fun _ : H × Fin (M+1) => (Sum.inr () : GhostTrotterVertex V M)) =
        ghostTrotterDst d := by funext e; cases e <;> rfl
  have hJ : fkAddGhostCoupling (graphFKCoupling (V := V) M J g) (ghostLineMeshDirections M D) t =
      ghostTrotterStrength M J g B := by
    funext e
    rcases e with e|⟨j,k⟩
    · rfl
    · simp [fkAddGhostCoupling,ghostLineMeshDirections,ghostTrotterStrength,B,mul_div_assoc]
  unfold fkGhostEventProbability fkPinnedEventProbability
  dsimp only
  rw [hs,hd,hJ]
  simp_rw [ghostPermanent_fkFree_eq_twice_plus]
  let X := ghostPermanentPlusWeight M s d line J B g
  have hnum := ghostExtra_fkPinned_eventMass M s d line J B g P
  have hden := ghostExtra_fkPinned_eventMass M s d line J B g (fun _ => True)
  simp only [ite_true] at hden
  trans (∑ a : GhostTrotterEdge V E H M → Bool, if P (a ∘ Sum.inl) then X a else 0) /
      (∑ a, X a)
  · calc
      _ = (2 * ∑ a : GhostTrotterEdge V E H M → Bool, if P (a ∘ Sum.inl) then X a else 0) /
          (2 * ∑ a, X a) := by
        apply congrArg₂ (· / ·)
        · rw [Finset.mul_sum]
          apply Finset.sum_congr (by ext; simp)
          intro a _
          by_cases h : P (a ∘ Sum.inl) <;> simp [h,X]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr (by ext; simp)
          intro a _
          rfl
      _ = _ := mul_div_mul_left _ _ (by norm_num)
  · apply congrArg₂ (· / ·)
    · convert hnum.symm using 1
      all_goals apply Finset.sum_congr (by ext a; simp); intro a _; rfl
    · convert hden.symm using 1
      all_goals apply Finset.sum_congr (by ext a; simp); intro a _; rfl

def ghostMeshLineNoCross (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ) : ℝ :=
  fkGhostEventProbability
    (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
    (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
    (graphFKCoupling M J g) (ghostLineMeshDirections M D)
    (fun a => ¬meshMaskedColumnCross s d mask A B a) t

section Physical
variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

def ghostContinuumLineNoCross (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hD : ∀ x, 0 ≤ D x) (hg : 0 ≤ g) (ht : 0 ≤ t) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw
     (Sum.elim J (fun h => t*D h)) (fun e => match e with
      | .inl e => hJ e
      | .inr h => mul_nonneg ht (hD h)) g hg)
    (circleGraphUnpinnedClusters (ghostFieldGraphSrc s line) (ghostFieldGraphDst d)
      ({Sum.inr ()} : Set (V ⊕ Unit)) ∅)
    (fun w => if ¬circleMaskedColumnCross (ghostFieldGraphSrc s line) (ghostFieldGraphDst d)
      (Sum.elim mask (fun _ => false)) (Sum.elim A (fun _ => False))
      (Sum.elim B (fun _ => False)) ∅ w then 1 else 0)

theorem ghostMeshLineNoCross_tendsto_continuum (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hD : ∀ x, 0 ≤ D x) (hg : 0 < g) (ht : 0 ≤ t) :
    Tendsto (fun M => ghostMeshLineNoCross M s d line J D g mask A B t) atTop
      (𝓝 (ghostContinuumLineNoCross s d line J D g mask A B t hJ hD hg.le ht)) := by
  let J' := Sum.elim J (fun h => t*D h)
  have hJ' (e : E ⊕ H) : 0 ≤ J' e := by
    rcases e with e|h
    · exact hJ e
    · exact mul_nonneg ht (hD h)
  let r := graphPoissonTotalIntensity (V := V ⊕ Unit) J' hJ' g hg.le
  let p (e : (E ⊕ H) ⊕ (V ⊕ Unit)) := graphPoissonMarkIntensity J' hJ' g hg.le e / r
  have hr : 0 < r := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset ((E ⊕ H) ⊕ (V ⊕ Unit))))
      (f := graphPoissonMarkIntensity J' hJ' g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (.inr ())))
    exact (show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hh
  have hp : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr.ne'
  have he (c : (E ⊕ H) ⊕ (V ⊕ Unit)) : r*p c = graphPoissonMarkIntensity J' hJ' g hg.le c := by
    simp [p,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hr.ne']
  have hS (e : E ⊕ H) : (r:ℝ)*(p (.inl e):ℝ) = 2*J' e := by
    rw [← NNReal.coe_mul,he]
    rfl
  have hT (x : V ⊕ Unit) : (r:ℝ)*(p (.inr x):ℝ) = g := by
    rw [← NNReal.coe_mul,he]
    rfl
  have hlim := graphPinnedMesh_noCross_tendsto_circle (ghostFieldGraphSrc s line) (ghostFieldGraphDst d)
    J' hJ' g hg ∅ (extraGraphGhostSet V) (Sum.elim mask (fun _ => false))
    (Sum.elim A (fun _ => False)) (Sum.elim B (fun _ => False)) r p hp hS hT ∅ (by simp)
  have hOne : ((↑(∅ : Finset (V ⊕ Unit)) ∪ ↑(extraGraphGhostSet V)) : Set (V ⊕ Unit)) =
      {Sum.inr ()} := by simp [extraGraphGhostSet]
  rw [hOne] at hlim
  apply hlim.congr
  intro M
  unfold ghostMeshLineNoCross
  rw [ghostLineMeshEvent_eq_pinned]
  congr 1
  funext a
  exact propext (ghostMeshMaskedColumnCross_iff s d line mask A B a).not
end Physical
end TFIMCKG
