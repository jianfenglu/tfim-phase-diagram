module
public import TFIMCKG.OrderedFKRectFaceFailure
public import TFIMCKG.OrderedFKFaceArmLimit
public import TFIMCKG.OrderedPlainStripLaw

/-! Exact normalization of the three finite-rectangle failure
terms, in a form to which both continuum path limits apply. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedFKEventMass_div_eq_average {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (P : (E → Bool) → Prop) :
    orderedFKEventMass s d J P / fkFreePartition s d J =
      fkFreeAverage s d J (fun w => if P w then 1 else 0) := by
  unfold orderedFKEventMass fkFreeAverage
  apply congrArg₂ (· / ·) _ rfl
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

theorem orderedFKFaceContact_empty_iff {V E : Type*} {M : ℕ}
    (s d : E → V) (mask : E → Bool) (I T : Finset V)
    (w : GraphFKEdge V E M → Bool) :
    orderedMeshFaceContacts s d mask I T w = ∅ ↔
      ¬meshMaskedColumnCross s d mask (· ∈ I) (· ∈ T) w := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨⟨x,t⟩,⟨y,u⟩,hx,hy,hconn⟩
    exact h x (Finset.mem_filter.mpr ⟨hx,t,y,hy,u,hconn⟩)
  · intro h x hx
    obtain ⟨hxI,t,y,hy,u,hconn⟩ := Finset.mem_filter.mp hx
    exact h ⟨(x,t),(y,u),hxI,hy,hconn⟩

def orderedRectBottomSources {n h : ℕ} (U : Finset (Fin (n+1))) : Finset (OrderedRectSite n h) :=
  U.image orderedRectFaceBottom

theorem orderedRectFaceArm_iff_generic {M n h : ℕ} (U : Finset (Fin (n+1)))
    (T : Finset (OrderedRectSite n h))
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) :
    orderedRectFaceArm U T w ↔
      orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
        (· ∈ orderedRectBottomSources U) (· ∈ T) w := by
  rw [orderedMeshFaceArmAsCross_iff_seam]
  constructor
  · rintro ⟨x,hx,hClear,y,hy,u,hconn⟩
    exact ⟨orderedRectFaceBottom x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hClear,(y,u),hy,hconn⟩
  · rintro ⟨x,hx,hClear,⟨y,u⟩,hy,hconn⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨q,hq,hClear,y,hy,u,hconn⟩

theorem orderedFKRectFace_noArm_normalized {M n h d : ℕ}
    (hd : d ≤ h) (hPos : 0 < d) (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
    (k : ℕ) (hk : 2*k ≤ M) (m r j : ℕ) (hmr : m+r ≤ j) (hj : j ≤ U.card)
    (J : OrderedRectBond n h → ℝ) (g K B : ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hJ : ∀ e, K ≤ J e)
    (hB : ∀ x, ∑ e ∈ Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x), J e ≤ B)
    (hDisj : Disjoint (U.map (orderedRectFaceEmbed hd)) T) :
    let s := @orderedRectBondSrc n h
    let t := @orderedRectBondDst n h
    let η := ((k:ℝ)+1)/((M:ℝ)+1)
    let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
    let q := 4*g^2*(((2*k:ℕ):ℝ)/((M:ℝ)+1))
    orderedMeshFaceArmFailure s t J g (· ∈ orderedRectBottomSources U) (· ∈ T) M ≤
      (U.card.choose j:ℝ) * Real.exp (2*B*(j:ℝ)) *
        orderedPlainMeshNoCross M s t J g (orderedRectFaceOldMask n h d)
          (· ∈ U.map (orderedRectFaceEmbed hd)) (· ∈ T) +
      ((U.card.choose r:ℝ)*q^r+(1-p)^m) := by
  classical
  dsimp only
  let s := @orderedRectBondSrc n h
  let t := @orderedRectBondDst n h
  let H : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → ℝ := graphFKCoupling M J g
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst t) H
  let Z := fkFreePartition (graphFKSrc s) (graphFKDst t) H
  let eta := ((k:ℝ)+1)/((M:ℝ)+1)
  let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*eta))) * (1-Real.exp (-K))^(d-1)
  let q := 4*g^2*(((2*k:ℕ):ℝ)/((M:ℝ)+1))
  let S := U.map (orderedRectFaceEmbed hd)
  let noContact := fun w => orderedMeshFaceContacts (M := M) s t (orderedRectFaceOldMask n h d) S T w = ∅
  let noArm := fun w => ¬orderedRectFaceArm (M := M) U T w
  have hZ : 0 < Z := fkFreePartition_pos _ _ _ (graphFKCoupling_nonneg M J g hg (fun e => hK.trans (hJ e)))
  have h0 := orderedFKRectFace_noArm_explicit (M := M) hd hPos U T k hk m r j hmr hj J g K B hg hK hJ hB hDisj
  change mass noArm ≤ (U.card.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*mass noContact +
    ((U.card.choose r:ℝ)*q^r+(1-p)^m)*Z at h0
  have hDiv := div_le_div_of_nonneg_right h0 hZ.le
  rw [add_div,mul_div_assoc,mul_div_assoc,div_self hZ.ne',mul_one] at hDiv
  have hNoArm : mass noArm / Z =
      orderedMeshFaceArmFailure s t J g (· ∈ orderedRectBottomSources U) (· ∈ T) M := by
    have hF : noArm = fun w => ¬orderedMeshFaceArmAsCross s t
        (· ∈ orderedRectBottomSources U) (· ∈ T) w :=
      funext (fun w => propext (orderedRectFaceArm_iff_generic U T w).not)
    rw [hF]
    unfold mass Z orderedMeshFaceArmFailure
    rw [orderedFKEventMass_div_eq_average]
    congr 1
    funext w
    by_cases h : orderedMeshFaceArmAsCross s t (· ∈ orderedRectBottomSources U) (· ∈ T) w <;> simp [h]
  have hNoContact : mass noContact / Z =
      orderedPlainMeshNoCross M s t J g (orderedRectFaceOldMask n h d) (· ∈ S) (· ∈ T) := by
    have hF : noContact = fun w => ¬meshMaskedColumnCross s t
        (orderedRectFaceOldMask n h d) (· ∈ S) (· ∈ T) w :=
      funext (fun w => propext (orderedFKFaceContact_empty_iff s t _ S T w))
    rw [hF]
    unfold mass Z orderedPlainMeshNoCross
    rw [orderedFKEventMass_div_eq_average]
    congr 1
    funext w
    by_cases hz : meshMaskedColumnCross s t (orderedRectFaceOldMask n h d) (· ∈ S) (· ∈ T) w <;> simp [hz]
  rwa [hNoArm,hNoContact] at hDiv

end TFIMCKG
