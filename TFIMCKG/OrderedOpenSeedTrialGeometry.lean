module
public import TFIMCKG.OrderedOpenLocalArmRegistration

/-! Only measured core sites require open collar charts. At all
other vertices the read-set default is all bits and imposes no
stochastic assertion. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedOpenSeedTrial (L M R : ℕ) (x : Site L) : Set (FKTrotterEdge L M .free) :=
  if h : OrderedOpenCenterFits x R then Set.range (orderedOpenCenterEdge h M) else Set.univ

theorem orderedOpenSeedTrial_eq_of_fit {L M R : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R) :
    orderedOpenSeedTrial L M R x=Set.range (orderedOpenCenterEdge h M) := by
  unfold orderedOpenSeedTrial
  rw [dif_pos h]

theorem orderedOpenSeedTrial_reads
    (L M R r : ℕ) (hr : r≤R) (S : Set (FKTrotterVertex L M)) (x : Site L) :
    OrderedFKReadsOn (orderedOpenSeedTrial L M R x)
      (fun w=>¬orderedFKBlockLocalArm fkTrotterSrc fkTrotterDst
        (orderedTrotterSupMetric .free) w S (fun y : Site L=>(y,0)) r x) := by
  by_cases hx : OrderedOpenCenterFits x R
  · rw [orderedOpenSeedTrial_eq_of_fit hx]
    intro w v he
    let n := orderedTrotterSupMetric .free (x,(0 : Fin (M+1)))
    have heq : orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun z=>n z≤r)
           (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) w)=
         orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun z=>n z≤r)
           (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) v) := by
      funext a
      by_cases ha : n (fkTrotterSrc a)≤r ∧ n (fkTrotterDst a)≤r
      · have hl := (orderedOpenCenter_chart_range hx M 0 (fkTrotterSrc a)).mpr (ha.1.trans hr)
        have hr' := (orderedOpenCenter_chart_range hx M 0 (fkTrotterDst a)).mpr (ha.2.trans hr)
        have hB := (orderedOpenBoxMesh_range _ _ hx.fitX hx.fitY M a).mpr ⟨hl,hr'⟩
        simp [orderedAnnulusRegionMask,ha,he a hB]
      · simp [orderedAnnulusRegionMask,ha]
    unfold orderedFKBlockLocalArm orderedFKRadialArm
    dsimp only
    rw [heq]
  · intro w v he
    have hw : w=v := funext fun a=>he a (by simp [orderedOpenSeedTrial,hx])
    rw [hw]

theorem orderedOpenSeedTrials_disjoint_by_color {L M R d : ℕ} {x y : Site L}
    (hd : 2*R<d) (hX : OrderedOpenCenterFits x R) (hY : OrderedOpenCenterFits y R)
    (hne : x≠y)
    (hColor : orderedBlockResidueColor d (by omega) (x.1.val,x.2.val)=
      orderedBlockResidueColor d (by omega) (y.1.val,y.2.val)) :
    Disjoint (orderedOpenSeedTrial L M R x) (orderedOpenSeedTrial L M R y) := by
  rw [orderedOpenSeedTrial_eq_of_fit hX,orderedOpenSeedTrial_eq_of_fit hY]
  apply Set.disjoint_left.mpr
  intro e he₁ he₂
  let z := fkTrotterSrc e
  have hZX := (orderedOpenBoxMesh_range _ _ hX.fitX hX.fitY M e).mp he₁
  have hZY := (orderedOpenBoxMesh_range _ _ hY.fitX hY.fitY M e).mp he₂
  have h₁ := (orderedOpenCenter_chart_range hX M 0 z).mp hZX.1
  have h₂ := (orderedOpenCenter_chart_range hY M 0 z).mp hZY.1
  have hNe : (x.1.val,x.2.val)≠(y.1.val,y.2.val) := fun h=>hne
    (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  have hD := ordered_sameColor_boxes_disjoint R d hd hNe hColor
  have hSep := Set.disjoint_left.mp hD
  apply hSep (a:=(z.1.1.val,z.1.2.val))
  · have hx : Nat.dist x.1.val z.1.1.val≤R := (le_max_left _ _).trans h₁
    have hy : Nat.dist x.2.val z.1.2.val≤R := (le_max_right _ _).trans h₁
    change x.1.val≤z.1.1.val+R ∧ z.1.1.val≤x.1.val+R ∧
      x.2.val≤z.1.2.val+R ∧ z.1.2.val≤x.2.val+R
    unfold Nat.dist at hx hy
    omega
  · have hx : Nat.dist y.1.val z.1.1.val≤R := (le_max_left _ _).trans h₂
    have hy : Nat.dist y.2.val z.1.2.val≤R := (le_max_right _ _).trans h₂
    change y.1.val≤z.1.1.val+R ∧ z.1.1.val≤y.1.val+R ∧
      y.2.val≤z.1.2.val+R ∧ z.1.2.val≤y.2.val+R
    unfold Nat.dist at hx hy
    omega

end TFIMCKG
