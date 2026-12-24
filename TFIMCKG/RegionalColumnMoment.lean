module
public import TFIMCKG.FilteredWeightedMoment

/-! From spatial/clock tails at fixed time to amplitude-sensitive true
column moments of the regional Gaussian evolution. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Kronecker
variable {ι : Type*} [Fintype ι]

private theorem rcmPowerExp (p : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, (1+(k:ℝ))^p*Real.exp (-a*(k:ℝ))≤D := by
  let f (k : ℕ) := (k:ℝ)^p*Real.exp (-a*(k:ℝ))
  have h : Summable f := Real.summable_pow_mul_exp_neg_nat_mul p ha
  have h0 (k : ℕ) : 0≤f k := by dsimp [f]; positivity
  refine ⟨Real.exp a*∑' k,f k, mul_nonneg (Real.exp_pos _).le (tsum_nonneg h0),?_⟩
  intro k
  have hh : f (k+1)≤∑' j,f j := by simpa using h.sum_le_tsum ({k+1} : Finset ℕ) (fun j _=>h0 j)
  calc
    _ = Real.exp a*f (k+1) := by
      dsimp only [f]; push_cast; rw [add_comm (k:ℝ) 1,← mul_left_comm,← Real.exp_add]
      congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

/-- A small global norm combined with an exponentially decaying far tail
gives small moments at every fixed order. The square root loss in the second
term is critical for preserving smallness in the residual amplitude. -/
theorem physical_moment_of_exp_far (p : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ D : ℝ, 0≤D ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (s : ℕ)
      {ι : Type*} [Fintype ι] (A : ι→SpinCutMatrix (Site L)) (U V : ℝ), 0≤V → ‖regionalKrausColumn A‖≤U →
      (∀ r : ℕ, s<r → ∃ P : ι→SpinCutMatrix (Site L),
        (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
        ‖regionalKrausColumn (fun j=>P j-A j)‖≤V*Real.exp (-a*(r:ℝ))) →
    PhysicalColumnMoment b x p A ((1+(s:ℝ))^p*U+D*Real.sqrt (U*V)) := by
  obtain ⟨D,hD,hh⟩ := rcmPowerExp p (a/2) (half_pos ha)
  refine ⟨D,hD,?_⟩
  intro L b x s ι _ A U V hV hU ht
  have hU₀ := (norm_nonneg _).trans hU
  have hUS : U≤(1+(s:ℝ))^p*U := le_mul_of_one_le_left hU₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s]))
  have hz (j : ι) : (0 : SpinCutMatrix (Site L))-A j= -A j := zero_sub _
  have hzN : ‖regionalKrausColumn (fun j=>(0 : SpinCutMatrix (Site L))-A j)‖=‖regionalKrausColumn A‖ := by
    simp_rw [hz]; exact norm_neg _
  constructor
  · exact hU.trans (hUS.trans (le_add_of_nonneg_right (mul_nonneg hD (Real.sqrt_nonneg _))))
  · intro r
    by_cases hr : s<r
    · obtain ⟨P,hP,he⟩ := ht r hr
      let v := V*Real.exp (-a*(r:ℝ))
      have hv : 0≤v := mul_nonneg hV (Real.exp_pos _).le
      have hloc : ∃ T : ι→SpinCutMatrix (Site L), (∀ j,T j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
            ‖regionalKrausColumn (fun j=>T j-A j)‖≤min U v := by
        by_cases huv : U≤v
        · refine ⟨fun _ => 0,fun _ => (spinCutAlgebra _).zero_mem,?_⟩; rw [min_eq_left huv,hzN]; exact hU
        · refine ⟨P,hP,?_⟩; rw [min_eq_right (le_of_not_ge huv)]; exact he
      obtain ⟨T,ht',hT⟩ := hloc
      refine ⟨T,ht',?_⟩
      have hm : min U v≤Real.sqrt (U*v) := by
        apply Real.le_sqrt_of_sq_le; rw [pow_two]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hU₀ hv) hU₀
      have hi : Real.sqrt (U*v) = Real.sqrt (U*V)*Real.exp (-(a/2)*(r:ℝ)) := by
        rw [show U*v=(U*V)*Real.exp (-a*(r:ℝ)) by dsimp only [v]; ring,Real.sqrt_mul (mul_nonneg hU₀ hV),
          ← Real.exp_half]; congr 2; ring
      calc
        _ ≤ (1+(r:ℝ))^p*(Real.sqrt (U*V)*Real.exp (-(a/2)*(r:ℝ))) :=
          mul_le_mul_of_nonneg_left (hT.trans (hm.trans_eq hi)) (by positivity)
        _ = ((1+(r:ℝ))^p*Real.exp (-(a/2)*(r:ℝ)))*Real.sqrt (U*V) := by ring
        _ ≤ D*Real.sqrt (U*V) := mul_le_mul_of_nonneg_right (hh r) (Real.sqrt_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · refine ⟨fun _=>0,fun _=>(spinCutAlgebra _).zero_mem,?_⟩
      rw [hzN]
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hD (Real.sqrt_nonneg _)))
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (by exact_mod_cast le_of_not_gt hr) _) p)
        hU (norm_nonneg _) (by positivity)

theorem spin_anchor_contains_subball {L : ℕ} (b : Boundary) (x : Site L) (s r : ℕ) (hsr : s≤r)
    {y : Site L} (hy : y∈spinLightConeBall b x s) :
    spinLightConeBall b y (r-s)⊆spinLightConeBall b x r := by
  intro z hz
  have hx := (mem_spinLightConeBall_iff_dist b x y s).mp hy
  have hz' := (mem_spinLightConeBall_iff_dist b y z (r-s)).mp hz
  have ht := (tfimCutGraph_reachable b x y).dist_triangle_left z
  exact (mem_spinLightConeBall_iff_dist b x z r).mpr (by omega)

/-- If the regional clock and the source core fit inside the effective
length s, the leakage outside radius r>4(s+1) is exponentially small in r.
This trades the actual time prefactor for a transparent clock condition. -/
theorem regional_sqrt_clock_tail {θ C X : ℝ} (hθ : 0<θ) (hC : 0≤C) {s r : ℕ}
    (hr : 4*(s+1)<r) (hX : X≤Real.exp (θ*(s:ℝ))) :
    Real.sqrt (2*(X*C*Real.exp (-θ*(((r-s:ℕ):ℝ)-1)))) ≤
      Real.sqrt (2*C)*Real.exp (-(θ/4)*(r:ℝ)) := by
  have hr' : (4:ℝ)*((s:ℝ)+1)<(r:ℝ) := by exact_mod_cast hr
  have he : Real.exp (θ*(s:ℝ))*Real.exp (-θ*(((r-s:ℕ):ℝ)-1)) ≤ Real.exp (-(θ/2)*(r:ℝ)) := by
    rw [← Real.exp_add,Nat.cast_sub (by omega : s≤r)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hr'.le hθ.le]
  calc
    _ ≤ Real.sqrt ((2*C)*Real.exp (-(θ/2)*(r:ℝ))) := by
      apply Real.sqrt_le_sqrt
      calc
        _ = 2*C*(X*Real.exp (-θ*(((r-s:ℕ):ℝ)-1))) := by ring
        _ ≤ 2*C*(Real.exp (θ*(s:ℝ))*Real.exp (-θ*(((r-s:ℕ):ℝ)-1))) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0≤2*C),← Real.exp_half]; congr 2; ring


/-- The literal Hermitian regional Kraus family, in the bar/density factors'
original basis. The fourth-root dressing is not included in this definition. -/
def tfimRegionalH (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L)) (t : ℝ) (ht : 0≤t) :=
  let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
  let Γ := entropyCanonicalKraus (tfimRegionalSemigroupCP L b K g B t ht).toLinearMap
  entropyHermitianKrausList R Γ

/-- Literal anti-Hermitian transport partner for an arbitrary Hermitian
undressed residual, with the modular smoothing dictated by the Gibbs state. -/
def tfimRegionalC (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L)) (t : ℝ)
    (ht : 0≤t) (O : SpinCutMatrix (Site L)) :=
  fun j => entropyTransportPartner (bohrMultiplier (hamiltonian_isHermitian L b K g) gaussianParentBohrTimeMultiplier O)
    (tfimRegionalH L b K g B t ht j)

set_option maxHeartbeats 1600000 in
theorem tfimRegional_dressedH_norm (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L)) (t : ℝ) (ht : 0≤t) :
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    ‖regionalKrausColumn (fun j=>entropyKrausConjugate R (tfimRegionalH L b K g B t ht j))‖=1 :=
  regional_dressed_column_norm (hamiltonian_isHermitian L b K g)
    (fun j : B × Fin 3 => pauliProposals L (j.1.1,j.2)) (fun _=>pauliProposals_isHermitian L _) t ht

set_option maxHeartbeats 1600000 in
theorem tfimRegional_dressedC_norm_le (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L))
    (t : ℝ) (ht : 0≤t) (O : SpinCutMatrix (Site L)) :
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    ‖regionalKrausColumn (fun j=>entropyKrausConjugate R (tfimRegionalC L b K g B t ht O j))‖≤‖entropyPartnerLeftSource H O‖ := by
  intro H R
  simp only [tfimRegionalC,entropyKrausConjugate_partner]
  apply (regional_partner_column_le _ _).trans_eq
  rw [tfimRegional_dressedH_norm,mul_one]; rfl

set_option maxHeartbeats 1600000 in
/-- The unfiltered normalized H list of the original regional dynamics has
a pth locality moment controlled by its radius and its *actual* clock. Only
input is t|B|≤exp(θs), not a locality or mixing certificate. -/
theorem tfimRegional_H_moment (K g : ℝ) (p : ℕ) :
    ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (B : Finset (Site L))
      (s : ℕ), B⊆spinLightConeBall b x s → ∀ (t : ℝ) (ht : 0≤t),
      t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) →
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    PhysicalColumnMoment b x p (fun j=>entropyKrausConjugate R (tfimRegionalH L b K g B t ht j))
      ((1+4*((s:ℝ)+1))^p+C) := by
  obtain ⟨θ,C,hθ,_,hC,h⟩ := tfimRegional_localized_dressed_column K g
  let a := θ/4
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨D,hD,hgeom⟩ := rcmPowerExp p a ha
  let V := Real.sqrt (2*C)
  have hV : 0≤V := Real.sqrt_nonneg _
  refine ⟨θ,V*D,hθ,mul_nonneg hV hD,?_⟩
  intro L b x B s hB t ht hclock R
  let A j := entropyKrausConjugate R (tfimRegionalH L b K g B t ht j)
  have hA : ‖regionalKrausColumn A‖=1 := tfimRegional_dressedH_norm L b K g B t ht
  have hw : 1≤(1+4*((s:ℝ)+1))^p := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  constructor
  · rw [hA]; exact hw.trans (le_add_of_nonneg_right (mul_nonneg hV hD))
  · intro r
    let S := spinLightConeBall b x r
    by_cases hr : 4*(s+1)<r
    · have hs : ∀y∈B,spinLightConeBall b y (r-s)⊆S := fun _ hy=>spin_anchor_contains_subball b x s r (by omega) (hB hy)
      obtain ⟨P,hP⟩ := h L b B S (r-s) (by omega) hs t ht
      let T j := spinEmbedInterior S (P j)
      refine ⟨T,fun j=>spinEmbedInterior_mem S (P j),?_⟩
      have he : ‖regionalKrausColumn (fun j=>T j-A j)‖≤V*Real.exp (-a*(r:ℝ)) :=
        (norm_sub_rev (regionalKrausColumn T) (regionalKrausColumn A)).le.trans (hP.trans (regional_sqrt_clock_tail hθ hC hr hclock))
      calc
        _ ≤ (1+(r:ℝ))^p*(V*Real.exp (-a*(r:ℝ))) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = V*((1+(r:ℝ))^p*Real.exp (-a*(r:ℝ))) := by ring
        _ ≤ V*D := mul_le_mul_of_nonneg_left (hgeom r) hV
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · refine ⟨fun _=>0,fun _=>(spinCutAlgebra _).zero_mem,?_⟩
      have hz : ‖regionalKrausColumn (fun j=>(0 : SpinCutMatrix (Site L))-A j)‖=1 := by
        simp only [zero_sub]; exact (norm_neg _).trans hA
      change (1+(r:ℝ))^p*‖regionalKrausColumn (fun j=>0-A j)‖≤_
      rw [hz,mul_one]
      have hr' : (r:ℝ)≤4*((s:ℝ)+1) := by exact_mod_cast le_of_not_gt hr
      exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+(r:ℝ)≤1+4*((s:ℝ)+1)) p).trans
        (le_add_of_nonneg_right (mul_nonneg hV hD))

end TFIMCKG
