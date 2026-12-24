module
public import TFIMCKG.OrderedFKRectFaceComplete
public import TFIMCKG.OrderedFKFaceContacts
public import TFIMCKG.OrderedFKTemporalDefectCount

/-! Finite exposed-face assembly in the actual open rectangle. The
only unfilled probabilistic input is the no-contact crossing bound
on the retained upper rectangle; sparse contacts and temporal
regularity are paid by the original joint law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

def orderedRectFaceEmbed {n h d : ℕ} (hd : d ≤ h) : Fin (n+1) ↪ OrderedRectSite n h :=
  ⟨orderedRectFacePoint hd,fun _ _ e => congrArg Prod.fst e⟩

@[simp] theorem orderedRectFaceEmbed_apply {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    orderedRectFaceEmbed hd x = orderedRectFacePoint hd x := rfl

theorem orderedRectFacePoint_upper {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    orderedRectFacePoint hd x ∈ orderedRectFaceUpper n h d :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩

theorem orderedRectFaceExposed_point {M n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1))
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) (t : Fin (M+1)) :
    orderedRectFaceExposed d w (.inr (orderedRectFacePoint hd x,t)) =
      w (.inr (orderedRectFacePoint hd x,t)) := by
  have hmem : (.inr (orderedRectFacePoint hd x,t) : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M) ∈
      orderedMeshExposedCells M (orderedRectFaceOldMask n h d) (orderedRectFaceUpper n h d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,orderedRectFacePoint_upper hd x⟩
  simp [orderedRectFaceExposed,orderedMeshExpose,hmem]

theorem orderedRectFaceRegular_map_eq {M n h d : ℕ} (hd : d ≤ h)
    (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
    (k : ℕ) (hk : 2*k ≤ M)
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) :
    (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).map (orderedRectFaceEmbed hd) =
      orderedMeshFaceContacts orderedRectBondSrc orderedRectBondDst (orderedRectFaceOldMask n h d)
        (U.map (orderedRectFaceEmbed hd)) T w \
      ((U.map (orderedRectFaceEmbed hd)).filter fun z =>
        orderedMeshTemporalDefect z (orderedMeshShortPairs M (2*k) hk) w) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hxU,hDef,t,y,hy,v,hconn⟩ := Finset.mem_filter.mp hx
    have hc : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (maskedGraphMesh (orderedRectFaceOldMask n h d) w) (orderedRectFacePoint hd x,t) (y,v) :=
      fkIntrinsicConnected_mono (orderedMeshExpose_le_new _ _ le_rfl _ _) hconn
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨x,hxU,rfl⟩,t,y,hy,v,hc⟩,?_⟩
    intro hbad
    obtain ⟨q,hq,h₁,h₂⟩ := (Finset.mem_filter.mp hbad).2
    apply hDef
    exact ⟨q,hq,by simpa only [orderedRectFaceEmbed_apply,orderedRectFaceExposed_point] using h₁,
      by simpa only [orderedRectFaceEmbed_apply,orderedRectFaceExposed_point] using h₂⟩
  · intro hz
    obtain ⟨hc,hDef⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hx,t,y,hy,v,hconn⟩ := Finset.mem_filter.mp hc
    obtain ⟨x,hxU,rfl⟩ := Finset.mem_map.mp hx
    have hContact := (orderedMeshExpose_connection_of_old orderedRectBondSrc orderedRectBondDst
      (orderedRectFaceOldMask n h d) (orderedRectFaceUpper n h d)
      (orderedRectFaceOldMask_mem n h d) w hconn).2 (orderedRectFacePoint_upper hd x)
    refine Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hxU,?_,t,y,hy,v,hContact⟩,rfl⟩
    intro hbad
    obtain ⟨q,hq,h₁,h₂⟩ := hbad
    exact hDef (Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,hxU,rfl⟩,
      q,hq,by simpa only [orderedRectFaceEmbed_apply,orderedRectFaceExposed_point] using h₁,
      by simpa only [orderedRectFaceEmbed_apply,orderedRectFaceExposed_point] using h₂⟩)

private theorem orderedFKEventMass_or_le_add (V E : Type*) [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P Q : (E → Bool) → Prop) :
    orderedFKEventMass s d J (fun w => P w ∨ Q w) ≤
      orderedFKEventMass s d J P + orderedFKEventMass s d J Q := by
  unfold orderedFKEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hn := fkFreeBondMarginal_nonneg s d J hJ w
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp,hq,hn]

private theorem ordered_card_le_card_sdiff_add {α : Type*} [DecidableEq α] (X Y : Finset α) :
    X.card ≤ (X \ Y).card + Y.card := by
  classical
  have hsub : X ⊆ (X \ Y) ∪ Y := by
    intro x hx
    by_cases h : x ∈ Y <;> simp [hx,h]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Quantitative rectangular exposed-face bound in the actual sampled
mesh. No independent surrogate law is used. The first term is the
historical no-contact input, the second the short-gap price, and the
third the exact positive fresh-corridor rate. -/
theorem orderedFKRectFace_noArm_explicit {M n h d : ℕ}
    (hd : d ≤ h) (hPos : 0 < d) (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
    (k : ℕ) (hk : 2*k ≤ M) (m r j : ℕ) (hmr : m+r ≤ j) (hj : j ≤ U.card)
    (J : OrderedRectBond n h → ℝ) (g K B : ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hJ : ∀ e, K ≤ J e)
    (hB : ∀ x, ∑ e ∈ Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x), J e ≤ B)
    (hDisj : Disjoint (U.map (orderedRectFaceEmbed hd)) T) :
    let s := @orderedRectBondSrc n h
    let t := @orderedRectBondDst n h
    let H : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → ℝ := graphFKCoupling M J g
    let η := ((k:ℝ)+1)/((M:ℝ)+1)
    let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
    let q := 4*g^2*(((2*k:ℕ):ℝ)/((M:ℝ)+1))
    orderedFKEventMass (graphFKSrc s) (graphFKDst t) H (fun w => ¬orderedRectFaceArm U T w) ≤
      (U.card.choose j:ℝ) * Real.exp (2*B*(j:ℝ)) *
        orderedFKEventMass (graphFKSrc s) (graphFKDst t) H
          (fun w => orderedMeshFaceContacts s t (orderedRectFaceOldMask n h d)
            (U.map (orderedRectFaceEmbed hd)) T w = ∅) +
      ((U.card.choose r:ℝ)*q^r+(1-p)^m) * fkFreePartition (graphFKSrc s) (graphFKDst t) H := by
  classical
  dsimp only
  let s := @orderedRectBondSrc n h
  let t := @orderedRectBondDst n h
  let H : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → ℝ := graphFKCoupling M J g
  let I := U.map (orderedRectFaceEmbed hd)
  let Contacts := orderedMeshFaceContacts s t (orderedRectFaceOldMask n h d) I T (M := M)
  let defects (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) := I.filter fun z => orderedMeshTemporalDefect z (orderedMeshShortPairs M (2*k) hk) w
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst t) H
  let Z := fkFreePartition (graphFKSrc s) (graphFKDst t) H
  let q := 4*g^2*(((2*k:ℕ):ℝ)/((M:ℝ)+1))
  let η := ((k:ℝ)+1)/((M:ℝ)+1)
  let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
  let Bad := fun w => (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).card < m
  have hJ₀ e : 0 ≤ J e := hK.trans (hJ e)
  have hH := graphFKCoupling_nonneg M J g hg hJ₀ (V := OrderedRectSite n h)
  have hCard : I.card = U.card := Finset.card_map _
  have hBad : mass Bad ≤ mass (fun w => (Contacts w).card ≤ j ∨ r ≤ (defects w).card) := by
    apply orderedFKEventMass_mono _ _ _ hH
    intro w hw
    change (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).card < m at hw
    have h := congrArg Finset.card (orderedRectFaceRegular_map_eq hd U T k hk w)
    rw [Finset.card_map] at h
    change (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).card =
      (Contacts w \ defects w).card at h
    have hlt : (Contacts w \ defects w).card < m := h ▸ hw
    have h' := ordered_card_le_card_sdiff_add (Contacts w) (defects w)
    by_cases hr : r ≤ (defects w).card
    · exact Or.inr hr
    · exact Or.inl (by omega)
  have hContact := orderedFKMeshFaceContacts_card_le (M := M)
    s t J g hJ₀ hg (orderedRectFaceOldMask n h d) I T hDisj j (hCard.symm ▸ hj) B (by
      intro x
      convert hB x using 1
      congr 1
      ext e
      simp [s,t])
  rw [hCard] at hContact
  have hDef := orderedFKMeshShortPairs_count_le (M := M) s t J g hJ₀ hg I (2*k) hk r
    (fun _ => True) (fun _ _ _ _ _ => Iff.rfl)
  have hCtr : mass (fun _ => True) = Z := by simp [mass,Z,orderedFKEventMass,fkFreePartition]
  have hEq : (fun w => True ∧ r ≤ (defects w).card) = (fun w => r ≤ (defects w).card) := by
    funext w
    apply propext
    simp
  change mass (fun w => True ∧ r ≤ (defects w).card) ≤ ((I.card.choose r:ℝ)*q^r)*mass (fun _ => True) at hDef
  rw [hCtr,hCard,hEq] at hDef
  have hFinish := orderedFKRectFace_noArm_from_regular (M := M) hd hPos U T k hk m J g K hg hK hJ
  change mass (fun w => ¬orderedRectFaceArm U T w) ≤ mass Bad +(1-p)^m*Z at hFinish
  have hSum := hFinish.trans (add_le_add (hBad.trans
    (orderedFKEventMass_or_le_add _ _ _ _ _ hH _ _)) (le_refl ((1-p)^m*Z)))
  have hAdd := add_le_add (add_le_add hContact hDef) (le_refl ((1-p)^m*Z))
  exact hSum.trans (hAdd.trans_eq (by ring))

end TFIMCKG
