module
public import TFIMCKG.ExteriorTiltedPauliEigenmode
public import TFIMCKG.ProductNumberExpectation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The product excitation coordinates align with the actual physical
Weyl eigenvectors; no ad-hoc product or unnamed on-site basis. -/
@[expose] public noncomputable section
namespace TFIMCKG
set_option maxHeartbeats 475000
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {s : Type*} [Fintype s] [DecidableEq s]

theorem exterior_tilt_walsh_rows (b c : SpinConfig s) :
    (∑ v:SpinConfig s,exteriorWalsh b v*exteriorWalsh c v)=
      if b=c then (Fintype.card (SpinConfig s):ℂ) else 0 := by
  classical
  by_cases h : b=c
  · subst c
    simp [exterior_walsh_self]
  obtain ⟨i,hi⟩ : ∃i,b i≠c i := by
    by_contra! hp
    exact h (funext hp)
  let F (v : SpinConfig s) := exteriorWalsh b v*exteriorWalsh c v
  have he (v : SpinConfig s) : F (exteriorFlipEquiv i v)=-F v := by
    change exteriorWalsh b (flip i v)*exteriorWalsh c (flip i v)=_
    rw [exterior_tilt_walsh_arg_flip,exterior_tilt_walsh_arg_flip]
    cases hb : b i <;> cases hc : c i <;> simp_all [F]
  have hh := (exteriorFlipEquiv i).sum_comp F
  simp_rw [he,Finset.sum_neg_distrib] at hh
  rw [if_neg h]
  change ∑v,F v=0
  linear_combination (-1/2:ℂ)*hh

private theorem exterior_tilt_walsh_star (b v : SpinConfig s) :
    star (exteriorWalsh b v)=exteriorWalsh b v := by
  unfold exteriorWalsh
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hb : b i <;> simp [hb,Complex.star_def]

theorem exterior_tilt_weyl_inner (z w : SpinConfig s×SpinConfig s) :
    inner ℂ (gaussianVectorizeEquiv _ (exteriorWeyl z.1 z.2))
      (gaussianVectorizeEquiv _ (exteriorWeyl w.1 w.2))=
      if z=w then (Fintype.card (SpinConfig s):ℂ) else 0 := by
  classical
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  rw [gaussianVectorize_inner]
  simp only [gaussianHSPairing,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.conjTranspose_apply,exteriorWeyl]
  by_cases hc : a=c
  · subst c
    have he (v : SpinConfig s) :
      (∑ u : SpinConfig s,
        star (if u=exteriorSpinXor a v then exteriorWalsh b v else 0)*
        (if u=exteriorSpinXor a v then exteriorWalsh d v else 0))=
        exteriorWalsh b v*exteriorWalsh d v := by
      rw [Finset.sum_eq_single (exteriorSpinXor a v)]
      · simp [exterior_tilt_walsh_star]
      · intro u _ hu
        simp [hu]
      · simp
    simp_rw [he]
    simpa using exterior_tilt_walsh_rows b d
  · have he (v u : SpinConfig s) :
      star (if u=exteriorSpinXor a v then exteriorWalsh b v else 0)*
        (if u=exteriorSpinXor c v then exteriorWalsh d v else 0)=0 := by
      by_cases hu : u=exteriorSpinXor a v
      · have hu' : u≠exteriorSpinXor c v := by
          intro h
          exact hc (((exterior_spin_xor_relation a u v).mp hu).trans
            ((exterior_spin_xor_relation c u v).mp h).symm)
        simp [hu']
      · simp [hu]
    simp only [Prod.mk.injEq,hc,false_and,ite_false]
    exact Finset.sum_eq_zero fun v _=>Finset.sum_eq_zero fun u _=>he v u

def exteriorTiltWeylScale (s : Type*) [Fintype s] [DecidableEq s] : ℝ :=
  (Real.sqrt (Fintype.card (SpinConfig s):ℝ))⁻¹

def exteriorTiltWeylVector (z : SpinConfig s×SpinConfig s) : ExteriorSpinHilbert s :=
  (exteriorTiltWeylScale s:ℂ) • gaussianVectorizeEquiv _ (exteriorWeyl z.1 z.2)

private theorem exterior_tilt_weyl_scale_pos (s : Type*) [Fintype s] [DecidableEq s] :
    0<exteriorTiltWeylScale s := by
  unfold exteriorTiltWeylScale
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=SpinConfig s)))

theorem exterior_tilt_weyl_orthonormal :
    Orthonormal ℂ (exteriorTiltWeylVector (s:=s)) := by
  classical
  rw [orthonormal_iff_ite]
  intro z w
  unfold exteriorTiltWeylVector
  rw [inner_smul_left,inner_smul_right,exterior_tilt_weyl_inner]
  have hp : 0<(Fintype.card (SpinConfig s):ℝ) := by exact_mod_cast Fintype.card_pos (α:=SpinConfig s)
  have hc : (Real.sqrt (Fintype.card (SpinConfig s):ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  by_cases h : z=w
  · rw [if_pos h,if_pos h]
    change star (exteriorTiltWeylScale s:ℂ)*((exteriorTiltWeylScale s:ℂ)*(Fintype.card (SpinConfig s):ℂ))=1
    rw [Complex.star_def,Complex.conj_ofReal]
    have hScale : (exteriorTiltWeylScale s:ℂ)=(Real.sqrt (Fintype.card (SpinConfig s):ℝ):ℂ)⁻¹ := by
      unfold exteriorTiltWeylScale
      exact Complex.ofReal_inv _
    have hs : (Real.sqrt (Fintype.card (SpinConfig s):ℝ):ℂ)^2=(Fintype.card (SpinConfig s):ℂ) := by
      exact_mod_cast Real.sq_sqrt hp.le
    rw [hScale,←hs]
    field_simp
  · simp [h]

theorem exterior_tilt_weyl_span :
    ⊤≤Submodule.span ℂ (Set.range (exteriorTiltWeylVector (s:=s))) := by
  intro y _
  obtain ⟨A,rfl⟩ := (gaussianVectorizeEquiv (SpinConfig s)).surjective y
  let P := Submodule.span ℂ (Set.range (exteriorTiltWeylVector (s:=s)))
  have hW (a b : SpinConfig s) : gaussianVectorizeEquiv _ (exteriorWeyl a b)∈P := by
    have h := P.smul_mem ((exteriorTiltWeylScale s:ℂ)⁻¹)
      (Submodule.subset_span (Set.mem_range_self (a,b)))
    simpa only [exteriorTiltWeylVector,smul_smul,inv_mul_cancel₀
      (show (exteriorTiltWeylScale s:ℂ)≠0 by exact_mod_cast (exterior_tilt_weyl_scale_pos s).ne'),one_smul] using h
  nth_rw 1 [exterior_weyl_expansion A]
  simp only [map_sum,map_smul]
  exact P.sum_mem (fun a _=>P.sum_mem (fun b _=>P.smul_mem _ (hW a b)))

def exteriorTiltWeylONB : OrthonormalBasis (SpinConfig s×SpinConfig s) ℂ (ExteriorSpinHilbert s) :=
  OrthonormalBasis.mk exterior_tilt_weyl_orthonormal exterior_tilt_weyl_span

theorem exterior_tilt_weyl_onb_eval (z : SpinConfig s×SpinConfig s) :
    exteriorTiltWeylONB z=exteriorTiltWeylVector z := by
  have h : (⇑(exteriorTiltWeylONB (s:=s)))=exteriorTiltWeylVector (s:=s) := by
    unfold exteriorTiltWeylONB
    exact OrthonormalBasis.coe_mk (v:=exteriorTiltWeylVector (s:=s))
      (exterior_tilt_weyl_orthonormal (s:=s)) (exterior_tilt_weyl_span (s:=s))
  exact congrFun h z

theorem exterior_tilt_weyl_onb_excited (z : SpinConfig s×SpinConfig s) (i : s) :
    exteriorTiltVacuumComplement i (exteriorTiltWeylONB z)=
      (if z.1 i=false ∧ z.2 i=false then (0:ℂ) else 1) • exteriorTiltWeylONB z := by
  rw [exterior_tilt_weyl_onb_eval,exteriorTiltWeylVector,map_smul,exterior_tilt_weyl_product_excitation,
    smul_smul,smul_smul,mul_comm]

/-- A canonical zero-preserving product label dictionary. -/
def exteriorTiltOneSiteLabel : Fin 4≃Bool×Bool where
  toFun z:=(decide (2≤z.val),decide (z.val%2=1))
  invFun z:=(if z.1 then (2:Fin 4) else 0)+(if z.2 then (1:Fin 4) else 0)
  left_inv := by decide
  right_inv := by decide

def exteriorTiltProductLabel (s : Type*) : ExcConfig s≃SpinConfig s×SpinConfig s where
  toFun z:=(fun i=>(exteriorTiltOneSiteLabel (z i)).1,fun i=>(exteriorTiltOneSiteLabel (z i)).2)
  invFun z:=fun i=>exteriorTiltOneSiteLabel.symm (z.1 i,z.2 i)
  left_inv z:=by funext i;exact exteriorTiltOneSiteLabel.symm_apply_apply (z i)
  right_inv z:=by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (exteriorTiltOneSiteLabel.apply_symm_apply (z.1 i,z.2 i))
    · exact congrArg Prod.snd (exteriorTiltOneSiteLabel.apply_symm_apply (z.1 i,z.2 i))

theorem exterior_tilt_product_label_zero (z : ExcConfig s) (i : s) :
    ((exteriorTiltProductLabel s z).1 i=false ∧ (exteriorTiltProductLabel s z).2 i=false)↔z i=0 := by
  change ((exteriorTiltOneSiteLabel (z i)).1=false ∧ (exteriorTiltOneSiteLabel (z i)).2=false)↔z i=0
  exact (show ∀i : Fin 4, ((exteriorTiltOneSiteLabel i).1=false ∧ (exteriorTiltOneSiteLabel i).2=false)↔i=0 by decide) (z i)


def exteriorTiltProductONB (s : Type*) [Fintype s] [DecidableEq s] :
    OrthonormalBasis (ExcConfig s) ℂ (ExteriorSpinHilbert s) :=
  exteriorTiltWeylONB.reindex (exteriorTiltProductLabel s).symm

theorem exterior_tilt_product_onb_excited (z : ExcConfig s) (i : s) :
    exteriorTiltVacuumComplement i (exteriorTiltProductONB s z)=
      (if z i≠0 then (1:ℂ) else 0) • exteriorTiltProductONB s z := by
  unfold exteriorTiltProductONB
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm,exterior_tilt_weyl_onb_excited]
  simp only [exterior_tilt_product_label_zero]
  by_cases hz : z i=0 <;> simp [hz]

theorem exterior_tilt_number_site_physical {L : ℕ} (i : Site L) (v : ExteriorSpinHilbert (Site L)) :
    exteriorTiltVacuumComplement i v=
      (exteriorTiltProductONB (Site L)).repr.symm
        ((Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i))
          ((exteriorTiltProductONB (Site L)).repr v)) := by
  classical
  let B := exteriorTiltProductONB (Site L)
  let P := Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i)
  let A := B.repr.symm.toLinearEquiv.toLinearMap.comp (P.toLinearMap.comp B.repr.toLinearEquiv.toLinearMap)
  suffices he : (exteriorTiltVacuumComplement i).toLinearMap=A by exact congrFun (congrArg DFunLike.coe he) v
  apply B.toBasis.ext
  intro z
  change exteriorTiltVacuumComplement i (B z)=B.repr.symm (P (B.repr (B z)))
  rw [exterior_tilt_product_onb_excited,B.repr_self]
  have hP : P (EuclideanSpace.single z (1:ℂ))=
      (if z i≠0 then (1:ℂ) else 0) • EuclideanSpace.single z (1:ℂ) := by
    ext1 k
    change ((excitationSiteProjector i).mulVec (EuclideanSpace.single z (1:ℂ))) k=
      (if z i≠0 then (1:ℂ) else 0)*(EuclideanSpace.single z (1:ℂ)) k
    rw [excitationSiteProjector,Matrix.mulVec_diagonal]
    by_cases hk : k=z
    · subst k; simp [EuclideanSpace.single,PiLp.single_apply]
    · simp [EuclideanSpace.single,PiLp.single_apply,hk]
  rw [hP,map_smul,B.repr_symm_single]

theorem exterior_tilt_vacuum_complement_norm {L : ℕ} (i : Site L) :
    ‖exteriorTiltVacuumComplement i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [exterior_tilt_number_site_physical,LinearIsometryEquiv.norm_map]
  have hp : ‖excitationSiteProjector i‖≤1 := by
    rw [excitationSiteProjector,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases h : j i=0 <;> simp [h]
  have hP : ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i)‖≤1 :=
    (Matrix.cstar_norm_def _).symm.le.trans hp
  exact ((Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i)).le_opNorm _).trans
    (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right hP (norm_nonneg _))

end TFIMCKG
