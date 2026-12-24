module
public import TFIMCKG.OrderedFKFaceCalibration

/-! A common mesh-independent choice of contact density and
short-gap time window, producing the exposed-face exponential
estimate whenever the spatial no-contact input is exponential. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKFaceCalibration_all (B g K c₀ C₀ : ℝ) (d : ℕ)
    (hB : 0 ≤ B) (hg : 0 < g) (hK : 0 < K) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∃ η c A : ℝ, 0 < η ∧ η < 1/2 ∧ 0 < c ∧
      ∀ a : ℕ, A ≤ (a:ℝ) → ∃ m r j : ℕ, m+r ≤ j ∧ j ≤ a ∧
        ∀ u : ℝ, u ≤ C₀*Real.exp (-c₀*(a:ℝ)) →
          let q := 4*g^2*(2*η)
          let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
          (a.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*u + ((a.choose r:ℝ)*q^r + (1-p)^m) ≤
            (C₀+2)*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨ρ,hρ,hSparse⟩ := orderedFKFaceCalibration_sparse B c₀ hB hc₀
  let θ := min (ρ/2) (1/4)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθρ : 2*θ ≤ ρ := by have := min_le_left (ρ/2) (1/4 : ℝ); dsimp [θ]; linarith
  have hθ₁ : 2*θ ≤ 1 := by have := min_le_right (ρ/2) (1/4 : ℝ); dsimp [θ]; linarith
  let L := (Real.log 2+c₀)/(θ/2)
  let η := min (1/4) (Real.exp (-L)/(8*g^2))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  let q := 4*g^2*(2*η)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ Real.exp (-L) := by
    have he : η ≤ Real.exp (-L)/(8*g^2) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < 8*g^2)).mp he
    dsimp [q]
    nlinarith only [hh]
  let aa := 1-Real.exp (-(K*η))
  let bb := 1-Real.exp (-K)
  have hA : 0 < aa := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hK hη)))
  have hB' : 0 < bb := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hK))
  let p := Real.exp (-2*g*(d:ℝ)) * aa * bb^(d-1)
  have hp : 0 < p := mul_pos (mul_pos (Real.exp_pos _) hA) (pow_pos hB' _)
  have hp₁ : p ≤ 1 := by
    have hA₁ : aa ≤ 1 := by dsimp [aa]; linarith [Real.exp_pos (-(K*η))]
    have hB₁ : bb ≤ 1 := by dsimp [bb]; linarith [Real.exp_pos (-K)]
    have hexp : Real.exp (-2*g*(d:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hPos : 0 ≤ 2*g*(d:ℝ) := by positivity
      linarith)
    have hea : Real.exp (-2*g*(d:ℝ))*aa ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hexp hA₁ hA.le zero_le_one
    dsimp [p]
    simpa only [one_mul] using
      mul_le_mul hea (pow_le_one₀ hB'.le hB₁ (n:=d-1)) (pow_nonneg hB'.le _) zero_le_one
  let c := min (c₀/2) (p*(θ/2))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc₁ : c ≤ c₀/2 := min_le_left _ _
  have hc₂ : c ≤ p*(θ/2) := min_le_right _ _
  refine ⟨η,c,2/θ,hη,hη₁,hc,?_⟩
  intro a hLarge
  let r := ⌊θ*(a:ℝ)⌋₊
  let j := 2*r
  have ha : 0 ≤ (a:ℝ) := by positivity
  have hFloor : (r:ℝ) ≤ θ*(a:ℝ) := Nat.floor_le (mul_nonneg hθ.le ha)
  have hFloor' : θ*(a:ℝ) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hThreshold : 2 ≤ θ*(a:ℝ) := by
    rw [mul_comm θ]
    exact (div_le_iff₀ hθ).mp hLarge
  have hLower : (θ/2)*(a:ℝ) ≤ (r:ℝ) := by linarith only [hThreshold,hFloor']
  have hJθ : (j:ℝ) ≤ 2*θ*(a:ℝ) := by
    change ((2*r:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    push_cast
    linarith only [hFloor]
  have hj : j ≤ a := by
    have hcast : (j:ℝ) ≤ (a:ℝ) := hJθ.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₁ ha)
    exact_mod_cast hcast
  have hJρ : (j:ℝ) ≤ ρ*(a:ℝ) := hJθ.trans (mul_le_mul_of_nonneg_right hθρ ha)
  refine ⟨r,r,j,by simp [j,two_mul],hj,?_⟩
  intro u hu
  have hBr (b : ℝ) (hb : c ≤ b) : Real.exp (-b*(a:ℝ)) ≤ Real.exp (-c*(a:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) ha)
  have hS := hSparse a j hj hJρ
  have ht : (a.choose r:ℝ)*q^r ≤ Real.exp (-c₀*(a:ℝ)) :=
    orderedFKFaceCalibration_temporal (θ/2) c₀ q (by positivity) hq
      (by have he : -L = -(Real.log 2+c₀)/(θ/2) := by dsimp [L]; ring
          simpa only [he] using hq₁) a r (by dsimp [j] at hj; omega) hLower hc₀.le
  have hC := orderedFKFaceCalibration_corridor p (θ/2) hp.le hp₁ a r hLower
  have hSmall :
      (a.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*u ≤ C₀*Real.exp (-c*(a:ℝ)) := by
    calc
      _ ≤ (a.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*(C₀*Real.exp (-c₀*(a:ℝ))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = C₀*((a.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*Real.exp (-c₀*(a:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS.trans (hBr _ hc₁)) hC₀
  have hc₀' : c ≤ c₀ := hc₁.trans (by linarith)
  have hBnd := add_le_add hSmall (add_le_add (ht.trans (hBr _ hc₀')) (hC.trans (hBr _ hc₂)))
  exact hBnd.trans_eq (by ring)

end TFIMCKG
