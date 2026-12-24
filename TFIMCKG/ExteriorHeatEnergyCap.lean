module
public import TFIMCKG.ExteriorDoubledHeatKraus
public import TFIMCKG.TransportPhysicalHeat

/-! Exact spectral heat cap for the physical Gaussian parent, transferred
from its Euclidean matrix action back to Hilbert–Schmidt coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

def exteriorParentEuclideanMatrix {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) :
    Matrix (n×n) (n×n) ℂ :=
  transportEuclideanMatrix (-gaussianVectorGenerator hQ p)

theorem exteriorParentEuclideanMatrix_pos {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ)
    (hp : ∀j,(p j).IsHermitian) (hn : ∀j,‖p j‖≤1) :
    (exteriorParentEuclideanMatrix hQ p).PosSemidef := by
  apply transportEuclideanMatrix_pos
  · intro x y
    change inner ℂ (-(gaussianVectorGenerator hQ p x)) y=inner ℂ x (-(gaussianVectorGenerator hQ p y))
    rw [inner_neg_left,inner_neg_right,gaussianVectorGenerator_isSymmetric hQ p hp]
  · exact (gaussianParentOperator_norm_and_pos hQ p hp hn).2

theorem exterior_parent_vector_energy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ)
    (hp : ∀j,(p j).IsHermitian) (Y : Matrix n n ℂ) :
    transportHeatEnergy (exteriorParentEuclideanMatrix hQ p) (gaussianVectorizeEquiv n Y) =
      gaussianParentForm Q p Y := by
  have h (H : Matrix (n×n) (n×n) ℂ) (v : EuclideanSpace ℂ (n×n)) :
      transportHeatEnergy H v=(inner ℂ v (transportHeatAction H v)).re := by
    rw [transportHeatEnergy,transportHeatAction,EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp,dotProduct_comm]
  rw [h]
  unfold exteriorParentEuclideanMatrix
  rw [transportEuclideanMatrix_action]
  change (inner ℂ (gaussianVectorizeEquiv n Y) (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y)))).re=_
  rw [gaussianVectorGenerator_vec,←map_neg,gaussianVectorize_inner,gaussianHSPairing,
    ←gaussianParentForm_eq_neg_doubledGenerator hQ p hp]

theorem exterior_purificationHeatAction_exp {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (t : ℝ) (v : EuclideanSpace ℂ m) :
    transportHeatAction (purificationHeatP H t) v =
      NormedSpace.exp (((-t:ℝ):ℂ) • (Matrix.toEuclideanCLM (𝕜:=ℂ) H)) v := by
  let A : (Matrix m m ℂ)→ₐ[ℂ](EuclideanSpace ℂ m→L[ℂ]EuclideanSpace ℂ m) :=
    (Matrix.toEuclideanCLM (n:=m) (𝕜:=ℂ)).toAlgEquiv.toAlgHom
  have hc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ m→L[ℂ]EuclideanSpace ℂ m) := .restrictScalars ℚ ℂ _
  change A (NormedSpace.exp (((-t:ℝ):ℂ) • H)) v=_
  have h := NormedSpace.map_exp A hc (((-t:ℝ):ℂ) • H)
  rw [map_smul] at h
  rw [h]
  rfl

theorem exterior_parent_vector_heat {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ)
    (t : ℝ) (Y : Matrix n n ℂ) :
    transportHeatAction (purificationHeatP (exteriorParentEuclideanMatrix hQ p) t)
      (gaussianVectorizeEquiv n Y) =
    gaussianVectorizeEquiv n (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Y) := by
  let e := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  let A := e.conjContinuousAlgEquiv.toAlgHom
  let G := exteriorDoubledHeatGenerator hQ p
  let H := exteriorParentEuclideanMatrix hQ p
  have hH : Matrix.toEuclideanCLM (𝕜:=ℂ) H = (-gaussianVectorGenerator hQ p).toContinuousLinearMap := by
    ext1 v
    exact transportEuclideanMatrix_action _ v
  have hA : A G=(gaussianVectorGenerator hQ p).toContinuousLinearMap := by
    ext1 v
    obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective v
    exact (gaussianVectorGenerator_vec hQ p X).symm
  have hc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ→L[ℂ]Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) := .restrictScalars ℚ ℂ _
  have hScaled : ((-t:ℝ):ℂ) • Matrix.toEuclideanCLM (𝕜:=ℂ) H = A (t • G) := by
    rw [hH,Complex.ofReal_neg]
    have hN : (-gaussianVectorGenerator hQ p).toContinuousLinearMap =
        -(gaussianVectorGenerator hQ p).toContinuousLinearMap := by ext1 v; rfl
    rw [hN,smul_neg,neg_smul,neg_neg]
    change (t:ℂ) • _ = A ((t:ℂ) • G)
    rw [map_smul,hA]
  have hExp := NormedSpace.map_exp A hc (t • G)
  rw [exterior_purificationHeatAction_exp H t,hScaled,←hExp]
  rfl

theorem exterior_parent_energy_cap {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ)
    (hp : ∀j,(p j).IsHermitian) (hn : ∀j,‖p j‖≤1) (t : ℝ) (ht : 0<t) (Y : Matrix n n ℂ) :
    gaussianParentForm Q p (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Y)≤
      cutHSNorm Y^2/(2*Real.exp 1*t) := by
  have H := transportHeatAction_cap (exteriorParentEuclideanMatrix_pos hQ p hp hn) t ht
    (gaussianVectorizeEquiv n Y)
  rw [exterior_parent_vector_heat hQ p t,exterior_parent_vector_energy hQ p hp,
    gaussianVectorize_norm_sq,←cutHSNorm_sq] at H
  exact H

/-- The Euclidean heat is a contraction, including its exact squared norm. -/
theorem exterior_heat_action_contraction {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.PosSemidef) (t : ℝ) (ht : 0≤t)
    (v : EuclideanSpace ℂ m) :
    ‖transportHeatAction (purificationHeatP H t) v‖^2 ≤ ‖v‖^2 := by
  let h := hH.isHermitian
  let U : Matrix m m ℂ := h.eigenvectorUnitary
  let d (i : m) : ℝ := Real.exp (-2*t*h.eigenvalues i)
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hpos : (1-purificationHeatP H (2*t)).PosSemidef := by
    rw [purificationHeatP,exp_smul_spectral h]
    change (1-U*Matrix.diagonal _*Uᴴ).PosSemidef
    have hEq (D : Matrix m m ℂ) : 1-U*D*Uᴴ = U*(1-D)*Uᴴ := by
      calc
        _ = U*Uᴴ-U*D*Uᴴ := by rw [hU]
        _ = _ := by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    rw [hEq]
    have hP : ((1:Matrix m m ℂ) -
        Matrix.diagonal (fun i => Complex.exp ((↑(-(2*t)):ℂ)*(h.eigenvalues i:ℂ)))).PosSemidef := by
      let f (i : m) : ℂ := Complex.exp ((↑(-(2*t)):ℂ)*(h.eigenvalues i:ℂ))
      have hf : (1:Matrix m m ℂ)-Matrix.diagonal f = Matrix.diagonal (fun i=>1-f i) := by
        ext i j
        by_cases hij : i=j
        · subst j
          simp [Matrix.diagonal_apply_eq]
        · simp [hij,Matrix.one_apply_ne hij]
      change ((1:Matrix m m ℂ)-Matrix.diagonal f).PosSemidef
      rw [hf,Matrix.posSemidef_diagonal_iff]
      intro i
      have hd : Complex.exp ((↑(-(2*t)):ℂ)*(h.eigenvalues i:ℂ)) = (d i:ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        ring_nf
      dsimp only [f]
      rw [hd]
      rw [←Complex.ofReal_one,←Complex.ofReal_sub]
      have hh : 0≤1-d i := by
        unfold d
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith : -2*t≤0) (hH.eigenvalues_nonneg i)))
      exact_mod_cast hh
    simpa only [Matrix.conjTranspose_conjTranspose,mul_assoc] using
      hP.conjTranspose_mul_mul_same Uᴴ
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  have hprod : purificationHeatP H t * purificationHeatP H t = purificationHeatP H (2*t) := by
    unfold purificationHeatP
    rw [←NormedSpace.exp_add_of_commute (Commute.refl _)]
    congr 1
    rw [←add_smul]
    congr 1
    push_cast
    ring
  have hb := transportHeatEnergy_nonneg hpos v
  rw [transportHeatEnergy_sub,transportHeatEnergy_one,sub_nonneg] at hb
  rw [←transportHeatEnergy_one,transportHeatEnergy_congr,Matrix.mul_one,purificationHeatP_star h,
    hprod]
  exact hb

theorem exterior_parent_heat_hs_contraction {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (hn : ∀j,‖p j‖≤1)
    (t : ℝ) (ht : 0≤t) (Y : Matrix n n ℂ) :
    cutHSNorm (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Y)^2 ≤ cutHSNorm Y^2 := by
  have H := exterior_heat_action_contraction (exteriorParentEuclideanMatrix_pos hQ p hp hn) t ht
    (gaussianVectorizeEquiv n Y)
  rw [exterior_parent_vector_heat hQ p t,gaussianVectorize_norm_sq,gaussianVectorize_norm_sq,
    ←cutHSNorm_sq,←cutHSNorm_sq] at H
  exact H

end TFIMCKG
