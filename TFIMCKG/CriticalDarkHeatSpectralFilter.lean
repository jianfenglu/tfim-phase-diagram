module
public import TFIMCKG.CriticalDarkHeatMomentFilter
public import TFIMCKG.CriticalChebyshevFilter
public import TFIMCKG.CriticalBornSignalBridge
public import TFIMCKG.GaussianExactGap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! The exact heat filter on the range of a positive parent, avoiding any
quantitative condition number for inverting the parent. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped InnerProductSpace CStarAlgebra ComplexOrder
open Polynomial
variable {L : ℕ}

theorem critical_heat_filter_norm_on_range (H : TFIMCellOp L) (hH : IsSelfAdjoint H)
    (δ ε : ℝ) (hδ : 0<δ) (hε : 0≤ε)
    (hband : ∀ t∈spectrum ℝ H, t=0 ∨ δ≤t)
    (P : ℝ[X]) (hp : ∀ v∈Set.Icc (0:ℝ) (Real.exp (-δ)), |P.eval v|≤ε)
    (Y : TFIMCellHilbert L) (hY : ∃ X, H X=Y) :
    ‖(aeval (NormedSpace.exp (-H)) P) Y‖≤ε*‖Y‖ := by
  let q : ℝ→ℝ := fun t => P.eval (Real.exp (-t))
  let f : ℝ→ℝ := fun t => min (t/δ) 1 * q t
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : cfc (fun t : ℝ=>Real.exp (-t)) H = NormedSpace.exp (-H) := by
    rw [cfc_comp_neg Real.exp H (Real.continuous_exp.continuousOn) hH, CFC.real_exp_eq_normedSpace_exp (hH.neg)]
  have hc : cfc q H=aeval (NormedSpace.exp (-H)) P := by
    have hh : IsSelfAdjoint (cfc (fun t : ℝ=>Real.exp (-t)) H) := cfc_predicate _ H
    dsimp only [q]
    rw [cfc_comp' P.eval (fun t : ℝ=>Real.exp (-t)) H P.continuous.continuousOn
      (by fun_prop) hH, cfc_polynomial P _ hh, he]
  have hval (t : ℝ) (ht : δ≤t) : f t=q t := by
    dsimp [f]
    rw [min_eq_right ((le_div_iff₀ hδ).2 (by simpa using ht)),one_mul]
  have hfn : ‖cfc f H‖≤ε := by
    apply norm_cfc_le hε
    intro t ht
    rcases hband t ht with h0|h1
    · subst t
      simp [f,hε]
    · rw [hval t h1,Real.norm_eq_abs]
      exact hp _ ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg h1)⟩
  have hprod : cfc f H*H=cfc q H*H := by
    calc
      cfc f H*H = cfc (fun t=>f t*t) H := by
        change cfc f H*H = cfc (fun t=>f t*id t) H
        rw [cfc_mul f id H hf.continuousOn continuous_id.continuousOn, cfc_id ℝ H hH]
      _ = cfc (fun t=>q t*t) H := by
        apply cfc_congr
        intro t ht
        rcases hband t ht with h0|h1
        · simp [h0]
        · exact congrArg (fun u : ℝ=>u*t) (hval t h1)
      _ = cfc q H*H := by
        change cfc (fun t=>q t*id t) H = cfc q H*H
        rw [cfc_mul q id H hq.continuousOn continuous_id.continuousOn, cfc_id ℝ H hH]
  obtain ⟨X,hX⟩ := hY
  have happly : (cfc f H) Y=(cfc q H) Y := by
    rw [←hX]
    exact DFunLike.congr_fun hprod X
  rw [←hc,←happly]
  exact ((cfc f H).le_opNorm Y).trans (mul_le_mul_of_nonneg_right hfn (norm_nonneg _))

set_option maxHeartbeats 2000000 in
theorem critical_heat_parent_band_and_range (H : TFIMCellOp L)
    (hH : IsSelfAdjoint H) (Ω : TFIMCellHilbert L) (hΩ : ‖Ω‖=1) (hv : H Ω=0)
    (δ : ℝ) (hδ : 0<δ)
    (hR : ∀ x, inner ℂ Ω x=0 → δ*‖x‖^2≤(inner ℂ x (H x)).re) :
    (∀ t∈spectrum ℝ H, t=0 ∨ δ≤t) ∧
    (∀ y, inner ℂ Ω y=0 → ∃ x, H x=y) := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  constructor
  · intro t ht
    by_cases ht0 : t=0
    · exact Or.inl ht0
    right
    have hc : (t:ℂ)∈spectrum ℂ H := spectrum.algebraMap_mem (R:=ℝ) ℂ (a:=H) ht
    rw [ContinuousLinearMap.spectrum_eq,←Module.End.hasEigenvalue_iff_mem_spectrum] at hc
    obtain ⟨x,hx,hx0⟩ := hc.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hx
    change H x=(t:ℂ) • x at hx
    have hc0 : inner ℂ Ω x=0 := by
      have hh := hsym Ω x
      change inner ℂ (H Ω) x=inner ℂ Ω (H x) at hh
      rw [hv,hx,inner_zero_left,inner_smul_right] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr ht0)
    have hh := hR x hc0
    rw [hx,inner_smul_right,Complex.re_ofReal_mul,
      show (inner ℂ x x).re=‖x‖^2 from (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm] at hh
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  · intro y hy
    have hyK : y∈H.kerᗮ := by
      apply (H.ker.mem_orthogonal y).2
      intro z hz
      have hz0 : H z=0 := hz
      let u : TFIMCellHilbert L := z-(inner ℂ Ω z) • Ω
      have hΩ' : inner ℂ Ω Ω=1 := by
        rw [inner_self_eq_norm_sq_to_K,hΩ]; norm_num
      have hu : inner ℂ Ω u=0 := by
        dsimp only [u]
        rw [inner_sub_right,inner_smul_right,hΩ',mul_one,sub_self]
      have hu0 : H u=0 := by dsimp [u]; rw [map_sub,map_smul,hz0,hv,smul_zero,sub_zero]
      have h := hR u hu
      rw [hu0,inner_zero_right,Complex.zero_re] at h
      have huZ : u=0 := by
        by_contra hn
        exact (not_lt_of_ge h) (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn)))
      have ze : z=(inner ℂ Ω z) • Ω := sub_eq_zero.mp huZ
      rw [ze,inner_smul_left,hy,mul_zero]
    have hs : H.adjoint=H := hH
    have hr := H.orthogonal_ker
    rw [hs,(H.range.closed_of_finiteDimensional).submodule_topologicalClosure_eq] at hr
    rw [hr] at hyK
    exact hyK

/-- The square-root scale retained after going from the heat spectrum to
the Chebyshev cutoff. Capping before filtering is independent of volume. -/
theorem critical_heat_cutoff_sqrt_lower {δ : ℝ} (hδ : 0<δ) :
    let τ := min δ 1
    let κ := 1-Real.exp (-τ)
    0≤κ ∧ κ<1 ∧ (min (Real.sqrt δ) 1)/2≤Real.sqrt κ := by
  let τ := min δ 1
  let κ := 1-Real.exp (-τ)
  have ht : 0<τ := lt_min hδ zero_lt_one
  have ht1 : τ≤1 := min_le_right _ _
  have hκ1 : κ<1 := by dsimp [κ]; linarith [Real.exp_pos (-τ)]
  have hκ : 0≤κ := sub_nonneg.mpr <| by
    have h := Real.exp_le_exp.mpr (neg_nonpos.mpr ht.le)
    simpa using h
  have he : Real.exp (-τ) ≤ (1+τ)⁻¹ := by
    rw [Real.exp_neg]
    refine (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 ?_
    simpa [add_comm] using Real.add_one_le_exp τ
  have hd : τ/2≤κ := by
    have hp : τ/2≤1-(1+τ)⁻¹ := by
      have hη : 0<1+τ := by positivity
      rw [inv_eq_one_div,le_sub_iff_add_le]
      have h : τ/2*(1+τ)+1≤1*(1+τ) := by
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      apply le_of_mul_le_mul_right _ hη
      rw [add_mul,one_div_mul_cancel hη.ne']
      exact h
    exact hp.trans (sub_le_sub_left he 1)
  have hs : min (Real.sqrt δ) 1 = Real.sqrt τ := by
    change min (Real.sqrt δ) 1 = Real.sqrt (min δ 1)
    by_cases h : δ≤1
    · rw [min_eq_left h, min_eq_left (by simpa using Real.sqrt_le_sqrt h)]
    · have hh : 1≤δ := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right hh, min_eq_right (by simpa using Real.sqrt_le_sqrt hh),Real.sqrt_one]
  refine ⟨hκ,hκ1,?_⟩
  rw [hs]
  apply (sq_le_sq₀ (by positivity : 0≤Real.sqrt τ/2) (Real.sqrt_nonneg _)).1
  rw [div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hκ]
  linarith

theorem critical_signal_estimate_from_heat_moments (H : TFIMCellOp L)
    (hH : IsSelfAdjoint H) (Ω A Y : TFIMCellHilbert L) (hΩ : ‖Ω‖=1)
    (hv : H Ω=0) (hy : inner ℂ Ω Y=0) (ha : ‖A‖≤1) (hyn : ‖Y‖≤1)
    (δ : ℝ) (hδ : 0<δ)
    (hR : ∀ x, inner ℂ Ω x=0 → δ*‖x‖^2≤(inner ℂ x (H x)).re)
    (m : ℕ) (D : ℝ) (hD : 0≤D)
    (hMom : ∀ k≤m, ‖inner ℂ A ((NormedSpace.exp (-H)^k) Y)-inner ℂ A Y‖≤D) :
    ‖inner ℂ A Y‖≤
    2*(m+1)*(7^m*D)+2*Real.exp (-(m:ℝ)*(min (Real.sqrt δ) 1/2)) := by
  let τ := min δ 1
  let κ := 1-Real.exp (-τ)
  obtain ⟨κ0,κ1,κR⟩ := critical_heat_cutoff_sqrt_lower hδ
  change 0≤κ at κ0
  change κ<1 at κ1
  change min (Real.sqrt δ) 1/2≤Real.sqrt κ at κR
  obtain ⟨P,hm,hP⟩ := exists_polynomial_eval_criticalChebyshevFilter m κ
  obtain ⟨p1,pB,_⟩ := criticalChebyshevFilter_bounds m κ0 κ1
  let E := 2*Real.exp (-(m:ℝ)*(min (Real.sqrt δ) 1/2))
  let V := (aeval (NormedSpace.exp (-H)) P) Y
  have e0 : 0≤E := by dsimp [E]; positivity
  have hp : ∀ v∈Set.Icc (0:ℝ) (Real.exp (-δ)), |P.eval v|≤E := by
    intro v hv
    rw [hP]
    have hκτ : 1-κ=Real.exp (-τ) := by dsimp [κ]; ring
    have hτδ : τ≤δ := min_le_left _ _
    have hv' : v∈Set.Icc (0:ℝ) (1-κ) :=
      ⟨hv.1,(hv.2.trans (Real.exp_le_exp.mpr (neg_le_neg hτδ))).trans_eq hκτ.symm⟩
    refine (criticalChebyshevFilter_sqrt_decay m κ0 κ1 hv').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left κR (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hb := critical_heat_parent_band_and_range H hH Ω hΩ hv δ hδ hR
  have hV : ‖V‖≤E*‖Y‖ := critical_heat_filter_norm_on_range H hH δ E hδ e0 hb.1 P hp Y (hb.2 Y hy)
  have hsig : ‖inner ℂ A V‖≤E :=
    (norm_inner_le_norm A V).trans ((mul_le_mul_of_nonneg_left
      (hV.trans (by simpa using mul_le_mul_of_nonneg_left hyn e0)) (norm_nonneg A)).trans
      (by simpa using (mul_le_mul_of_nonneg_right ha e0)))
  have hd := bounded_polynomial_read_from_power_moments (NormedSpace.exp (-H)) A Y P m D hD
    hm ((hP 1).trans p1) (fun t ht=>by rw [hP]; exact pB t ht) hMom
  change ‖inner ℂ A V-inner ℂ A Y‖≤_ at hd
  have hh : ‖inner ℂ A Y‖ ≤ ‖inner ℂ A Y-inner ℂ A V‖ + ‖inner ℂ A V‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le (inner ℂ A Y-inner ℂ A V) (inner ℂ A V))
  have hd' : ‖inner ℂ A Y-inner ℂ A V‖≤2*(m+1)*(7^m*D) := by
    rw [norm_sub_rev (inner ℂ A Y) (inner ℂ A V)]
    exact hd
  exact hh.trans (add_le_add hd' hsig)
/-- Positive parent for the actual normalized Gaussian CKG sampler. -/
def tfimCriticalHeatParent (L : ℕ) (b : Boundary) (K g : ℝ) : TFIMCellOp L :=
  (-tfimGaussianVectorGenerator L b K g).toContinuousLinearMap

theorem tfimCriticalHeatParent_eq_site_sum (L : ℕ) (b : Boundary) (K g : ℝ) :
    tfimCriticalHeatParent L b K g=∑ i, tfimSiteParent L b K g i :=
  (sum_tfimSiteParent L b K g).symm

theorem tfim_critical_born_signal_from_heat_moments (L : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (m : ℕ) (D : ℝ) (hD : 0≤D)
    (hMom :
      let Ω := tfimGaussianGibbsVector L b K g
      let A := physicalMagneticRead x Ω
      let Y := physicalMagneticRead y Ω
      ∀ k≤m, ‖inner ℂ A ((NormedSpace.exp (-tfimCriticalHeatParent L b K g)^k) Y)
        -inner ℂ A Y‖≤D) :
    |criticalBornCorrelation L b K g x y|≤ 2*(m+1)*(7^m*D) +
      2*Real.exp (-(m:ℝ)*(min (Real.sqrt (tfimGaussianKMSGap L b K g)) 1/2)) := by
  let Ω := tfimGaussianGibbsVector L b K g
  let H := tfimCriticalHeatParent L b K g
  let T := tfimGaussianVectorGenerator L b K g
  let A := physicalMagneticRead x Ω
  let Y := physicalMagneticRead y Ω
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hsz : 0<L := Nat.zero_lt_of_lt x.1.isLt
  have hsym : T.IsSymmetric :=
    gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
  have hH : IsSelfAdjoint H := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ (-(T u)) v=inner ℂ u (-(T v))
    rw [inner_neg_left,inner_neg_right,hsym]
  have hV : H Ω=0 := by
    change (tfimCriticalHeatParent L b K g) Ω=0
    rw [tfimCriticalHeatParent_eq_site_sum,_root_.sum_apply]
    exact Finset.sum_eq_zero fun i _=>tfimSiteParent_gibbsVector_zero L b K g i
  have hy : inner ℂ Ω Y=0 := physicalMagneticRead_centered b K g y
  have hB (i : Site L) : ‖physicalMagneticRead i Ω‖≤1 :=
    ((physicalMagneticRead i).le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm i)
  obtain ⟨hgap,_,hR,_⟩ := tfimGaussianKMSGap_characterization L b K g hsz
  have hr (v : TFIMCellHilbert L) (h : inner ℂ Ω v=0) :
      tfimGaussianKMSGap L b K g*‖v‖^2≤(inner ℂ v (H v)).re := by
    change _≤(inner ℂ v (-(T v))).re
    rw [inner_neg_right,Complex.neg_re]
    exact hR v h
  have hb := critical_signal_estimate_from_heat_moments H hH Ω A Y hΩ hV hy (hB x) (hB y)
    _ hgap hr m D hD hMom
  rw [←tfimSeparatedSignal_eq_abs_born]
  exact hb

end TFIMCKG
