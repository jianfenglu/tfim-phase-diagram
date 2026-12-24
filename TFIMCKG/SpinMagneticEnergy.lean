module
public import TFIMCKG.SpinBallGrowth
public import TFIMCKG.OrderedCutBridge

/-! # Locality of the physical magnetic Dirichlet energy
An exact full Gibbs term kills the Gibbs vector. Outside a cut the single-site
longitudinal insertion commutes with the cut term. Thus the norm after
applying the *full* term decays exponentially with the distance. Symmetry
then gives decay in the maximum of both distances in a mixed matrix element.
No square-root Hölder estimate is needed.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row (left magnetic) sign operator. -/
def orderedMagneticSign (i : ι) : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ :=
  witnessLeft fun s => spin (s i)

theorem orderedMagneticSign_norm_le (i : ι) : ‖orderedMagneticSign i‖ ≤ 1 :=
  witnessLeft_norm_le_one _ (fun s => by cases s i <;> norm_num [spin])

theorem orderedMagneticSign_commutes_cut (i : ι) {S : Set ι} (hi : i ∉ S)
    {T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ} (hT : doubledSupportedIn S T) :
    T * orderedMagneticSign i = orderedMagneticSign i * T := by
  ext u v
  simp only [orderedMagneticSign, witnessLeft, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : agreeOffRegion S u.1 v.1 ∧ agreeOffRegion S u.2 v.2
  · rw [h.1 i hi, mul_comm]
  · rw [hT u v h, zero_mul, mul_zero]

theorem orderedMagneticSign_norm_apply_le (i : ι) (u : EuclideanSpace ℂ (DoubledSpin ι)) :
    ‖act (orderedMagneticSign i) u‖ ≤ ‖u‖ := by
  apply ((act (orderedMagneticSign i)).le_opNorm u).trans
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact mul_le_of_le_one_left (norm_nonneg _) (orderedMagneticSign_norm_le _)

private theorem cut_force_of_commuting {n : Type*} [Fintype n] [DecidableEq n]
    (G T Z : Matrix n n ℂ) (Ω : EuclideanSpace ℂ n) (hCom : T*Z=Z*T)
    (hzero : act G Ω = 0) (hn : ‖Ω‖=1) (hZ : ‖Z‖ ≤ 1) :
    ‖act G (act Z Ω)‖ ≤ 2*‖G-T‖ := by
  have hc : G*Z-Z*G=(G-T)*Z-Z*(G-T) := by rw [Matrix.sub_mul, Matrix.mul_sub,hCom]; abel
  have hact : act (G*Z-Z*G) Ω = act G (act Z Ω) := by
    simp only [map_sub,map_mul,sub_apply,mul_apply_eq_comp,hzero,map_zero,sub_zero]
  calc
    _ = ‖act (G*Z-Z*G) Ω‖ := congrArg norm hact.symm
    _ ≤ ‖act (G*Z-Z*G)‖ * ‖Ω‖ := (act (G*Z-Z*G)).le_opNorm Ω
    _ = ‖(G-T)*Z-Z*(G-T)‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM,hn,mul_one,hc]
    _ ≤ ‖(G-T)*Z‖ + ‖Z*(G-T)‖ := norm_sub_le _ _
    _ ≤ ‖G-T‖*‖Z‖ + ‖Z‖*‖G-T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hZ (norm_nonneg (G-T))]

/-- Uniform single-term forcing estimate on an actual signed single-site insertion. -/
theorem tfimSiteParent_magnetic_force (K g : ℝ) :
    ∃ U c : ℝ, 0 ≤ U ∧ 0 < c ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
      let Ω := orderedGibbsVector _ (hamiltonian_isHermitian L b K g)
      let G := orderedParentCoordinateEquiv (tfimSiteParent L b K g x)
      ‖act G (act (orderedMagneticSign y) Ω)‖ ≤ U*Real.exp (-c*((tfimCutGraph L b).dist x y : ℝ)) := by
  obtain ⟨M,hM,hMbound⟩ := tfimSiteParent_uniform_size_cut_pos
  obtain ⟨C,c,hC,hc,hcut⟩ := tfimSiteParent_cut_norm_exp K g
  let U := max M (2*C)
  refine ⟨U,c,hM.trans (le_max_left _ _),hc,?_⟩
  intro L b x y Ω G
  let d := (tfimCutGraph L b).dist x y
  have hn : ‖Ω‖=1 := orderedGibbsVector_norm _
  have hz : act G Ω = 0 := orderedGaussianParentMatrix_gibbs_null _
    (fun a : Fin 3 => pauliProposals L (x,a)) (fun a => pauliProposals_isHermitian L (x,a))
  by_cases hd : d=0
  · change ‖_‖ ≤ U*Real.exp (-c*(d:ℝ))
    rw [hd]; norm_num
    have hv := (orderedMagneticSign_norm_apply_le y Ω).trans hn.le
    have hg : ‖G‖ ≤ M := by
      dsimp only [G]; rw [orderedParentCoordinateEquiv_norm]
      linarith [(hMbound L b K g x 1).1,norm_nonneg (tfimSiteCutParent L b K g x 1)]
    apply ((act G).le_opNorm (act (orderedMagneticSign y) Ω)).trans
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (hg.trans (le_max_left _ _))
  · let T := orderedParentCoordinateEquiv (tfimSiteCutParent L b K g x d)
    have hdist : y ∉ (spinLightConeBall b x d : Set (Site L)) := by
      intro hy
      exact (lt_irrefl d) ((mem_spinLightConeBall_iff_dist b x y _).mp hy)
    have hsupport : doubledSupportedIn (spinLightConeBall b x d : Set _) T :=
      tfim_orderedCutParent_supported _ _ _ _ _ _ (mem_spinLightConeBall_center _ _ (Nat.pos_of_ne_zero hd))
    have h := cut_force_of_commuting G T (orderedMagneticSign y) Ω
      (orderedMagneticSign_commutes_cut y hdist hsupport) hz hn (orderedMagneticSign_norm_le y)
    have hdiff : ‖G-T‖ ≤ C*Real.exp (-c*(d:ℝ)) := by
      dsimp only [G,T]; rw [← map_sub,orderedParentCoordinateEquiv_norm]
      exact hcut L b x d (Nat.pos_of_ne_zero hd)
    exact h.trans (by calc
      _ ≤ 2*(C*Real.exp (-c*(d:ℝ))) := by linarith
      _ = (2*C)*Real.exp (-c*(d:ℝ)) := by ring
      _ ≤ U*Real.exp (-c*(d:ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private theorem exp_max_split (c y z : ℝ) (hc : 0 ≤ c) (hzy : z ≤ y) :
    Real.exp (-c*y) ≤ Real.exp (-(c/2)*y)*Real.exp (-(c/2)*z) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hzy)]

/-- The total longitudinal insertion pays bounded energy per physical site,
uniformly over the square size and over free/periodic boundary. -/
theorem tfimSiteParent_magnetic_energy_uniform (K g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L),
      let Ω := orderedGibbsVector _ (hamiltonian_isHermitian L b K g)
      let W := ∑ y : Site L, act (orderedMagneticSign y) Ω
      let G := orderedParentCoordinateEquiv (tfimSiteParent L b K g x)
      (inner ℂ W (act G W)).re ≤ C := by
  obtain ⟨U,c,hU,hc,hForce⟩ := tfimSiteParent_magnetic_force K g
  obtain ⟨S,hS,hShell⟩ := spinGraph_exp_sum_uniform (c/2) (by positivity)
  refine ⟨U*S^2,by positivity,?_⟩
  intro L b x Ω W G
  let v := fun y : Site L => act (orderedMagneticSign y) Ω
  let d := fun y : Site L => ((tfimCutGraph L b).dist x y : ℝ)
  let w := fun y : Site L => Real.exp (-(c/2)*d y)
  have hn (i) : ‖v i‖ ≤ 1 := (orderedMagneticSign_norm_apply_le i Ω).trans (orderedGibbsVector_norm _).le
  have hHerm : G.IsHermitian := orderedGaussianParentMatrix_isHermitian _
    (fun a : Fin 3 => pauliProposals L (x,a)) (fun a => pauliProposals_isHermitian L (x,a))
  have hs : (act G).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (hHerm.isSelfAdjoint.map act)
  have hpair (i j) : ‖inner ℂ (v i) (act G (v j))‖ ≤ U*Real.exp (-c*d j) :=
    (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans (hForce L b x j))
  have hpair' (i j) : (inner ℂ (v i) (act G (v j))).re ≤ U*(w i*w j) := by
    apply (Complex.re_le_norm _).trans
    by_cases hij : d i ≤ d j
    · have h := exp_max_split c (d j) (d i) hc.le hij
      rw [mul_comm (Real.exp (-(c/2)*d j))] at h
      exact (hpair i j).trans (mul_le_mul_of_nonneg_left h hU)
    · have he : inner ℂ (act G (v i)) (v j) = inner ℂ (v i) (act G (v j)) := hs (v i) (v j)
      rw [← he, norm_inner_symm]
      exact (hpair j i).trans (mul_le_mul_of_nonneg_left
        (exp_max_split c (d i) (d j) hc.le (le_of_not_ge hij)) hU)
  change (inner ℂ (∑ i, v i) (act G (∑ j, v j))).re ≤ _
  rw [map_sum, sum_inner]
  simp only [inner_sum,Complex.re_sum]
  calc
    _ ≤ ∑ i, ∑ j, U*(w i*w j) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair' i j
    _ = U*(∑ i, w i)^2 := by simp only [pow_two,Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ U*S^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hShell L b x) 2) hU
end TFIMCKG
