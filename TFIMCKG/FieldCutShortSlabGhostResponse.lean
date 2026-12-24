module
public import TFIMCKG.FieldCutShortSlabConnect
public import TFIMCKG.OrderedFKExposedFaceProfiles
/-! Ghost response to a large time-zero component. Reveal the true good-rod
profile first, then use positive longitudinal marks on its distinct spatial
columns. The FK law stays coupled throughout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E : Type*} [Fintype V] [Fintype E]

def fieldSlabConnectedRods {M : ℕ} (m : ℕ) (s d : E → V) (o : V)
    (w : GhostTrotterEdge V E V M → Bool) : Finset V :=
  Finset.univ.filter (fun x => fieldSlabRodGood m x w ∧
    fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) o x)

theorem fieldSlabConnectedRods_profile_fresh {M : ℕ} (m : ℕ) (s d : E → V) (o : V)
    (S : Finset V) (x : V) (e : GhostTrotterEdge V E V M)
    (he : e ∈ fieldSlabGhostCells M m x) :
    orderedFKDoesNotRead (fun w => fieldSlabConnectedRods m s d o w = S) e := by
  intro w b
  let up := @Function.update (GhostTrotterEdge V E V M) (fun _ => Bool)
    (fun a b => Classical.propDecidable (a=b)) w e b
  change fieldSlabConnectedRods m s d o up = S ↔ _
  have hCoarse (j : E) : e ∉ fieldSlabCoarseCells M m s d j := fun hj =>
    (Finset.disjoint_left.mp (fieldSlabCoarseGhost_disjoint M m s d j x)) hj he
  have hRod (y : V) : e ∉ fieldSlabRodCells M m y := by
    intro hy
    obtain ⟨i,_,h₁⟩ := Finset.mem_map.mp hy
    obtain ⟨j,_,h₂⟩ := Finset.mem_map.mp he
    exact Sum.inl_ne_inr (h₁.trans h₂.symm)
  have hw : fieldSlabCoarseOpen m s d up = fieldSlabCoarseOpen m s d w := by
    funext j
    have heq := fieldSlabCoarse_support M m s d j e (hCoarse j) w b
    exact Bool.decide_congr heq
  have hR : fieldSlabConnectedRods m s d o up = fieldSlabConnectedRods m s d o w := by
    unfold fieldSlabConnectedRods
    congr 1
    funext y
    apply propext
    rw [hw]
    exact ((orderedFKEventSupport_allValue (fieldSlabRodCells M m y) true) e (hRod y) w b).and Iff.rfl
  rw [hR]

private theorem fieldSlabGhost_profile_selected {M m : ℕ} (hm : m ≤ M+1) (s d : E → V)
    (J : E → ℝ) (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) (hJ : ∀ e, 0 ≤ J e)
    (o : V) (S : Finset V) :
    let src := ghostTrotterSrc (n:=M) s (id : V → V)
    let dst := ghostTrotterDst (H:=V) (n:=M) d
    let W := ghostTrotterStrength (V:=V) M J g (fun _ : V => v)
    let A := fun w => fieldSlabConnectedRods m s d o w = S
    let Conn := fun w => fkIntrinsicConnected src dst w (.inr ()) (.inl (o,0))
    (1-Real.exp (-(v*((m:ℝ)/((M:ℝ)+1))*(S.card:ℝ)))) * orderedFKEventMass src dst W A ≤
      orderedFKEventMass src dst W (fun w => A w ∧ Conn w) := by
  intro src dst W A Conn
  let δ := (m:ℝ)/((M:ℝ)+1)
  let p := 1-Real.exp (-(v*δ))
  let C := fieldSlabGhostCells (V:=V) (E:=E) (H:=V) M m
  let B := fieldSlabGhostGood (V:=V) (E:=E) (H:=V) (M:=M) m
  have hW : ∀ e, 0 ≤ W e := fieldSlabGhostCoupling_nonneg M J _ g hg hJ (fun _ => hv)
  have h := orderedFKDisjointTrials_none_le src dst W A S C B (fun _ => p)
    (fun x _ e he => fieldSlabConnectedRods_profile_fresh m s d o S x e he)
    (fun _ _ _ _ hne => fieldSlabGhost_disjoint M m hne)
    (fun _ _ => orderedFKEventSupport_someOpen _)
    (fun _ _ => sub_le_self 1 (Real.exp_pos _).le)
    (fun x _ => fieldSlabGhost_trial M m hm s d id J _ g hg hJ (fun _=>hv) x)
  have hf (w) (hw : A w ∧ ¬Conn w) : A w ∧ ∀ x ∈ S, ¬B x w := by
    refine ⟨hw.1,fun x hx hbx => hw.2 ?_⟩
    have hh : x ∈ fieldSlabConnectedRods m s d o w := hw.1.symm ▸ hx
    obtain ⟨_,hRod,hCoarse⟩ := Finset.mem_filter.mp hh
    have H₁ := fieldSlabCoarse_connect s d id w o x hCoarse
    have H₂ := fieldSlabGhost_connect s d id w x hRod hbx
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ H₁ H₂)
  have hf' := (orderedFKEventMass_mono src dst W hW hf).trans h
  have hp : (∏ _x ∈ S, (1-p)) = Real.exp (-(v*δ*(S.card:ℝ))) := by
    have he : 1-p = Real.exp (-(v*δ)) := by unfold p; ring
    rw [he, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hp] at hf'
  have hsplit := orderedFKEventMass_split src dst W A Conn
  change (1-Real.exp (-(v*δ*(S.card:ℝ)))) * _ ≤ _
  linarith only [hf',hsplit]

theorem fieldSlabGhost_many_response {M m n : ℕ} (hm : m ≤ M+1) (s d : E → V)
    (J : E → ℝ) (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) (hJ : ∀ e, 0 ≤ J e)
    (o : V) :
    let src := ghostTrotterSrc (n:=M) s (id : V → V)
    let dst := ghostTrotterDst (H:=V) (n:=M) d
    let W := ghostTrotterStrength (V:=V) M J g (fun _ : V => v)
    (1-Real.exp (-(v*((m:ℝ)/((M:ℝ)+1))*(n:ℝ)))) *
      orderedFKEventMass src dst W (fun w => n ≤ (fieldSlabConnectedRods m s d o w).card) ≤
    orderedFKEventMass src dst W (fun w => fkIntrinsicConnected src dst w (.inr ()) (.inl (o,0))) := by
  intro src dst W
  let profile := fieldSlabConnectedRods (M:=M) m s d o
  let Conn := fun w => fkIntrinsicConnected src dst w (.inr ()) (.inl (o,0))
  let coef (k : ℕ) := 1-Real.exp (-(v*((m:ℝ)/((M:ℝ)+1))*(k:ℝ)))
  have hW : ∀ e, 0 ≤ W e := fieldSlabGhostCoupling_nonneg M J _ g hg hJ (fun _ => hv)
  change coef n * orderedFKEventMass src dst W _ ≤ orderedFKEventMass src dst W Conn
  rw [orderedFKEventMass_profile_sum src dst W profile (fun w => n ≤ (profile w).card),
    orderedFKEventMass_profile_sum src dst W profile Conn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : n ≤ S.card
  · have hE : (fun w => n ≤ (profile w).card ∧ profile w = S) = (fun w => profile w = S) := by
      funext w; apply propext
      exact ⟨And.right,fun h => ⟨h.symm ▸ hS,h⟩⟩
    rw [hE]
    have hc : coef n ≤ coef S.card := by
      have hn : (n:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast hS
      dsimp only [coef]
      apply sub_le_sub_left
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left hn (mul_nonneg hv (by positivity)))
    have h := (mul_le_mul_of_nonneg_right hc (orderedFKEventMass_nonneg src dst W hW _)).trans
      (fieldSlabGhost_profile_selected hm s d J g v hg hv hJ o S)
    exact h.trans_eq (orderedFKEventMass_congr src dst W _ _ (fun _ => and_comm))
  · have hE : (fun w => n ≤ (profile w).card ∧ profile w = S) = (fun _ => False) := by
      funext w; apply propext
      exact ⟨fun ⟨h₁,h₂⟩ => hS (h₂ ▸ h₁),False.elim⟩
    rw [hE]
    simp only [orderedFKEventMass,ite_false,Finset.sum_const_zero,mul_zero]
    exact orderedFKEventMass_nonneg src dst W hW _

end TFIMCKG
