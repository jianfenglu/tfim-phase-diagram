module
public import TFIMCKG.DisorderedLatticeMetric
/-! A small genuine periodic Manhattan ball admits one consistent
lift into an open square. Translation is an automorphism of the
underlying finite torus and preserves the metric, not just adjacency. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedCoordinateDistance_periodic_sub {N : ℕ} (x y : Fin N) :
    disorderedCoordinateDistance .periodic x y=min (y-x).val (N-(y-x).val) := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite y x
  have hx := x.isLt
  have hy := y.isLt
  unfold disorderedCoordinateDistance Nat.dist
  by_cases hp : x ≤ y
  · rw [ite_eq_left hp] at h
    have hp' : x.val ≤ y.val := hp
    have h' : (y-x).val=x.val-y.val+(y.val-x.val) := by omega
    rw [h']
  · rw [ite_eq_right hp] at h
    have hp' : y.val<x.val := Nat.lt_of_not_ge hp
    have h' : (y-x).val=N-(x.val-y.val+(y.val-x.val)) := by omega
    rw [h',show N-(N-(x.val-y.val+(y.val-x.val)))=x.val-y.val+(y.val-x.val) by omega,min_comm]

theorem disorderedLatticeDistance_translate {N : ℕ} [NeZero N] (a x y : Site N) :
    disorderedLatticeDistance .periodic (criticalSiteTranslate a x) (criticalSiteTranslate a y)=
      disorderedLatticeDistance .periodic x y := by
  unfold disorderedLatticeDistance
  simp only [disorderedCoordinateDistance_periodic_sub]
  change min (y.1+a.1-(x.1+a.1)).val (N-(y.1+a.1-(x.1+a.1)).val)+
      min (y.2+a.2-(x.2+a.2)).val (N-(y.2+a.2-(x.2+a.2)).val) = _
  simp only [add_sub_add_right_eq_sub]

private theorem disordered_center_coordinate_range {r N : ℕ} (h : 2*r+3≤N)
    (i j : Fin N) (hi : i.val=r+1) (hD : disorderedCoordinateDistance .periodic i j≤r) :
    1≤j.val ∧ j.val≤2*r+1 := by
  have hj := j.isLt
  change min (Nat.dist i.val j.val) (N-Nat.dist i.val j.val)≤r at hD
  by_cases hM : Nat.dist i.val j.val≤N-Nat.dist i.val j.val
  · rw [min_eq_left hM] at hD
    unfold Nat.dist at hD
    omega
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hM))] at hD
    unfold Nat.dist at hD
    omega

def disorderedCenteredTorusChart {r N : ℕ} [NeZero N] (h : 2*r+3≤N) (x : Site N) :
    Site (2*r+1) ↪ Site N :=
  let c := criticalTorusInner h (criticalBoxCenter r)
  let a : Site N := (x.1-c.1,x.2-c.2)
  (criticalTorusInner h).trans (criticalSiteTranslate a).toEmbedding

theorem disorderedCenteredTorusChart_center {r N : ℕ} [NeZero N] (h : 2*r+3≤N) (x : Site N) :
    disorderedCenteredTorusChart h x (criticalBoxCenter r)=x := by
  let c := criticalTorusInner h (criticalBoxCenter r)
  apply Prod.ext
  · change c.1+(x.1-c.1)=x.1
    rw [add_comm,sub_add_cancel]
  · change c.2+(x.2-c.2)=x.2
    rw [add_comm,sub_add_cancel]

theorem disorderedCenteredTorusChart_induced {r N : ℕ} [NeZero N] (h : 2*r+3≤N)
    (x : Site N) (u v : Site (2*r+1)) :
    adjacent .periodic (disorderedCenteredTorusChart h x u) (disorderedCenteredTorusChart h x v)=
      adjacent .free u v := by
  let c := criticalTorusInner h (criticalBoxCenter r)
  let a : Site N := (x.1-c.1,x.2-c.2)
  change adjacent .periodic (criticalSiteTranslate a (criticalTorusInner h u))
    (criticalSiteTranslate a (criticalTorusInner h v))=_
  rw [criticalSiteTranslate_adjacent,criticalTorusInner_induced]

theorem disorderedCenteredTorusChart_dist_from_center
    {r N : ℕ} [NeZero N] (h : 2*r+3≤N) (x : Site N) (u : Site (2*r+1)) :
    disorderedLatticeDistance .periodic x (disorderedCenteredTorusChart h x u)=
      disorderedLatticeDistance .free (criticalBoxCenter r) u := by
  let c := criticalTorusInner h (criticalBoxCenter r)
  let a : Site N := (x.1-c.1,x.2-c.2)
  have hx : criticalSiteTranslate a c=x := disorderedCenteredTorusChart_center h x
  change disorderedLatticeDistance .periodic x (criticalSiteTranslate a (criticalTorusInner h u))=_
  rw [←hx,disorderedLatticeDistance_translate]
  unfold disorderedLatticeDistance disorderedCoordinateDistance
  have hux := u.1.isLt
  have huy := u.2.isLt
  change min (Nat.dist (r+1-r+r) (r+1-r+u.1.val))
    (N-Nat.dist (r+1-r+r) (r+1-r+u.1.val))+
    min (Nat.dist (r+1-r+r) (r+1-r+u.2.val))
    (N-Nat.dist (r+1-r+r) (r+1-r+u.2.val))=
    Nat.dist r u.1.val+Nat.dist r u.2.val
  unfold Nat.dist
  simp only [min_def]
  split_ifs <;> omega

theorem disorderedCenteredTorusChart_contains_ball {r N : ℕ} [NeZero N] (h : 2*r+3≤N)
    (x z : Site N) (hz : disorderedLatticeDistance .periodic x z≤r) :
    ∃ u,disorderedCenteredTorusChart h x u=z := by
  let c := criticalTorusInner h (criticalBoxCenter r)
  let a : Site N := (x.1-c.1,x.2-c.2)
  let z' := (criticalSiteTranslate a).symm z
  have hc : criticalSiteTranslate a c=x := disorderedCenteredTorusChart_center h x
  have hZ : disorderedLatticeDistance .periodic c z'≤r := by
    have hT := disorderedLatticeDistance_translate a c z'
    rw [hc,(criticalSiteTranslate a).apply_symm_apply z] at hT
    exact hT ▸ hz
  have hc₁ : c.1.val=r+1 := by
    change r+1-r+r=r+1
    omega
  have hc₂ : c.2.val=r+1 := hc₁
  have h1 := disordered_center_coordinate_range h c.1 z'.1 hc₁
    (Nat.le_trans (Nat.le_add_right _ _) hZ)
  have h2 := disordered_center_coordinate_range h c.2 z'.2 hc₂
    (Nat.le_trans (Nat.le_add_left _ _) hZ)
  let u : Site (2*r+1) :=
    (⟨z'.1.val-1,by omega⟩,⟨z'.2.val-1,by omega⟩)
  refine ⟨u,?_⟩
  have hLift : criticalTorusInner h u=z' := by
    apply Prod.ext <;> apply Fin.ext
    · change r+1-r+(z'.1.val-1)=z'.1.val
      omega
    · change r+1-r+(z'.2.val-1)=z'.2.val
      omega
  change criticalSiteTranslate a (criticalTorusInner h u)=z
  rw [hLift,(criticalSiteTranslate a).apply_symm_apply]

end TFIMCKG
