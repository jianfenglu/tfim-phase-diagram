module
public import TFIMCKG.DisorderedSimonDistanceContraction
public import TFIMCKG.CriticalSimonTorusApplication
public import TFIMCKG.DisorderedTorusBallChart

/-! Translate the already verified pointwise Simon–Lieb inequality to
every origin and time slice of the actual finite torus, retaining the
same finite-square exit weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def disorderedSimonCenter {r L : ℕ} (h : 2*r+3≤L) : Site L :=
  criticalTorusInner h (criticalBoxCenter r)

def disorderedSimonOffset {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (x : Site L) : Site L :=
  (x.1-(disorderedSimonCenter h).1,x.2-(disorderedSimonCenter h).2)

def disorderedSimonMeshWeight (r n : ℕ) (K g : ℝ) (e : CriticalSquareExit r×Fin (n+1)) : ℝ :=
  Real.tanh (K/((n:ℝ)+1))*
    fkCriticalMeshCorrelation (2*r+1) n .free K g (criticalBoxCenter r)
      (criticalExitInner r e.1) e.2

theorem disorderedSimonMeshWeight_nonneg (r n : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (e : CriticalSquareExit r×Fin (n+1)) : 0≤disorderedSimonMeshWeight r n K g e := by
  unfold disorderedSimonMeshWeight
  apply mul_nonneg _ (fkCriticalMeshCorrelation_mem_unit _ _ _ _ _ hK hg _ _ _).1
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hK (by positivity))) (Real.cosh_pos _).le

theorem disorderedSimonMeshWeight_sum (r n : ℕ) (K g : ℝ) :
    (∑ e,disorderedSimonMeshWeight r n K g e)=criticalMeshExitCoeff r n K g := by
  simp only [disorderedSimonMeshWeight,criticalMeshExitCoeff,criticalMeshMean,Fintype.sum_prod_type,←Finset.mul_sum]
  field_simp

def disorderedSimonExitLift {r L n : ℕ} [NeZero L] (h : 2*r+3≤L)
    (x : FKTrotterVertex L n) (e : CriticalSquareExit r×Fin (n+1)) : FKTrotterVertex L n :=
  (criticalSiteTranslate (disorderedSimonOffset h x.1) (criticalTorusFace h e.1),e.2+x.2)

private theorem disorderedSimonInner_dist_le {r L : ℕ} [NeZero L] (h : 2*r+3≤L)
    (x : Site L) (z : Site (2*r+1)) :
    disorderedLatticeDistance .periodic x (disorderedCenteredTorusChart h x z)≤2*r := by
  rw [disorderedCenteredTorusChart_dist_from_center]
  have hz₁ := z.1.isLt
  have hz₂ := z.2.isLt
  change Nat.dist r z.1.val+Nat.dist r z.2.val≤2*r
  unfold Nat.dist
  omega

theorem disorderedSimonExitLift_dist {r L n : ℕ} [NeZero L] (h : 2*r+3≤L)
    (x : FKTrotterVertex L n) (e : CriticalSquareExit r×Fin (n+1)) :
    disorderedLatticeDistance .periodic x.1 (disorderedSimonExitLift h x e).1≤2*r+1 := by
  let z := disorderedCenteredTorusChart h x.1 (criticalExitInner r e.1)
  let y := (disorderedSimonExitLift h x e).1
  have hadj : adjacent .periodic z y=true := by
    let a := disorderedSimonOffset h x.1
    change adjacent .periodic (criticalSiteTranslate a (criticalTorusInner h (criticalExitInner r e.1)))
      (criticalSiteTranslate a (criticalTorusFace h e.1))=true
    rw [criticalSiteTranslate_adjacent]
    exact criticalTorusFaces_adjacent h e.1
  exact (disorderedLatticeDistance_triangle .periodic x.1 z y).trans
    (Nat.add_le_add (disorderedSimonInner_dist_le h x.1 _) (disorderedAdjacent_distance .periodic z y hadj))

theorem disorderedSimonMeshPair_step {r L n : ℕ} [NeZero L] (h : 2*r+3≤L)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (x y : FKTrotterVertex L n)
    (hxy : 2*r+1≤disorderedLatticeDistance .periodic x.1 y.1) :
    criticalMeshFullPair L n .periodic K g x.1 y.1 x.2 y.2≤
    ∑ e,disorderedSimonMeshWeight r n K g e*
      criticalMeshFullPair L n .periodic K g (disorderedSimonExitLift h x e).1 y.1
        (disorderedSimonExitLift h x e).2 y.2 := by
  let c := disorderedSimonCenter h
  let a := disorderedSimonOffset h x.1
  let v := criticalSiteTranslate a
  let z := v.symm y.1
  let t := y.2-x.2
  have hx : v c=x.1 := disorderedCenteredTorusChart_center h x.1
  have hz : v z=y.1 := v.apply_symm_apply _
  have htz : t+x.2=y.2 := sub_add_cancel _ _
  have hOut : z∉criticalTorusInside h := by
    intro hm
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hm
    have hY : disorderedCenteredTorusChart h x.1 w=y.1 :=
      (congrArg v hw).trans hz
    have hI := disorderedSimonInner_dist_le h x.1 w
    rw [hY] at hI
    omega
  have H := criticalPointwiseSimonLieb_for_torus h n K g hK hg z hOut t
  change criticalMeshFullPair L n .periodic K g c z 0 t≤
    ∑ e,disorderedSimonMeshWeight r n K g e*
      criticalMeshFullPair L n .periodic K g (criticalTorusFace h e.1) z e.2 t at H
  have hL := criticalMeshFullPair_translate n K g c z a 0 t x.2
  change _=criticalMeshFullPair L n .periodic K g (v c) (v z) (0+x.2) (t+x.2) at hL
  rw [hx,hz,zero_add,htz] at hL
  rw [←hL]
  refine H.trans_eq ?_
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have he := criticalMeshFullPair_translate n K g (criticalTorusFace h e.1) z a e.2 t x.2
  change _=criticalMeshFullPair L n .periodic K g
    (disorderedSimonExitLift h x e).1 (v z) (disorderedSimonExitLift h x e).2 (t+x.2) at he
  rwa [hz,htz] at he

theorem disorderedSimonTorus_mesh_geometric {r L : ℕ} [NeZero L] (h : 2*r+3≤L)
    (n : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (hc : criticalMeshExitCoeff r n K g≤1/2)
    (x y : FKTrotterVertex L n) :
    criticalMeshFullPair L n .periodic K g x.1 y.1 x.2 y.2≤
      (1/2:ℝ)^(disorderedLatticeDistance .periodic x.1 y.1/(2*r+1)) := by
  let X := FKTrotterVertex L n
  let D (x y : X) := disorderedLatticeDistance .periodic x.1 y.1
  let F (x y : X) := criticalMeshFullPair L n .periodic K g x.1 y.1 x.2 y.2
  let W (_ : X) := disorderedSimonMeshWeight r n K g
  let Z (x : X) := disorderedSimonExitLift h x
  have hs : 0<2*r+1 := by omega
  apply disordered_weighted_shell_geometric D (2*r+1) hs F W Z
  · intro a b
    exact (criticalMeshFullPair_mem_unit _ _ _ _ _ hK hg _ _ _ _).2
  · intro a e
    exact disorderedSimonMeshWeight_nonneg r n K g hK hg e
  · intro a
    change (∑ e,disorderedSimonMeshWeight r n K g e)≤1/2
    rwa [disorderedSimonMeshWeight_sum]
  · intro a b hab
    exact disorderedSimonMeshPair_step h K g hK hg a b hab
  · intro a b e
    exact (disorderedLatticeDistance_triangle .periodic a.1 (Z a e).1 b.1).trans
      (Nat.add_le_add_right (disorderedSimonExitLift_dist h a e) _)
  · exact Nat.div_mul_le_self _ _

end TFIMCKG
