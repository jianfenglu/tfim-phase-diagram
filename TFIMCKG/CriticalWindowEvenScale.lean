module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic
/-! Integer even volume selection in the disordered-side corollary:
the side, not its square, is of order sqrt(log(1/δ)/δ). -/
@[expose] public noncomputable section
namespace TFIMCKG
theorem criticalWindow_even_scale (N : ℕ) :
    ∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∃ L : ℕ,N≤L ∧ 0<L ∧ Even L ∧
      δ*(L:ℝ)^2≤32*Real.log ((L:ℝ)+2) ∧
      Real.log ((L:ℝ)+2)^6/(L:ℝ)^2 ≤64*δ*Real.log (1/δ)^5 := by
  let D:=10+Real.exp 1+(N:ℝ)^2
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨1/D,by positivity,?_⟩
  intro δ hδ hsmall
  let u:=1/δ
  have hu0 : 0<u := by dsimp [u];positivity
  have hDu : D≤u := (le_div_iff₀ hδ).mpr (by linarith only [(le_div_iff₀ hD).mp hsmall])
  have hu : 6≤u := by dsimp [D] at hDu;linarith [Real.exp_pos 1,sq_nonneg (N:ℝ)]
  have hNu : (N:ℝ)^2≤u := by dsimp [D] at hDu;linarith [Real.exp_pos 1]
  have heu : Real.exp 1≤u := by dsimp [D] at hDu;linarith [sq_nonneg (N:ℝ)]
  let l:=Real.log u
  have hl : 1≤l := by simpa [l] using Real.log_le_log (Real.exp_pos 1) heu
  have hlu : l≤u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  let v:=Real.sqrt (l*u)
  have hv : 0≤v := Real.sqrt_nonneg _
  have hv2 : v^2=l*u := Real.sq_sqrt (by positivity)
  have hv1 : 1≤v := by nlinarith [mul_le_mul_of_nonneg_right hl hu0.le]
  have hvu : v≤u := by nlinarith [mul_le_mul_of_nonneg_right hlu hu0.le]
  let L:=2*⌈v⌉₊
  have hlo : 2*v≤(L:ℝ) := by dsimp [L];push_cast;linarith [Nat.le_ceil v]
  have hhi : (L:ℝ)≤4*v := by dsimp [L];push_cast;linarith [Nat.ceil_lt_add_one hv]
  have hLr : 0<(L:ℝ) := by linarith
  have hlow : l*u≤(L:ℝ)^2 := by nlinarith [sq_le_sq₀ hv hLr.le |>.mpr (show v≤(L:ℝ) by linarith)]
  have hhigh : (L:ℝ)^2≤16*(l*u) := by nlinarith [(sq_le_sq₀ hLr.le (by positivity : 0≤4*v)).mpr hhi]
  have hLs : N≤L := by
    exact_mod_cast (by nlinarith [mul_le_mul_of_nonneg_right hl hu0.le,Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ)≤L)
  refine ⟨L,hLs,by exact_mod_cast hLr,⟨⌈v⌉₊,by dsimp [L];ring⟩,?_ ,?_⟩
  · have huH : u≤((L:ℝ)+2)^2 := by nlinarith [mul_le_mul_of_nonneg_right hl hu0.le]
    have hlog:=Real.log_le_log hu0 huH
    rw [Real.log_pow] at hlog
    have hprod:=mul_le_mul_of_nonneg_right hhigh hδ.le
    have hid : u*δ=1 := by dsimp [u];field_simp
    have key : 16*(l*u)*δ=16*l := by rw [mul_assoc,mul_assoc,hid,mul_one]
    rw [key] at hprod
    change l≤(2:ℝ)*Real.log ((L:ℝ)+2) at hlog
    linarith only [hlog,hprod]
  · have hLu : (L:ℝ)+2≤u^2 := by nlinarith [mul_nonneg (show 0≤u-6 by linarith) hu0.le]
    have hlg:=Real.log_le_log (show 0<(L:ℝ)+2 by positivity) hLu
    rw [Real.log_pow] at hlg
    change _ ≤ (2:ℕ)*l at hlg
    have hlg' : Real.log ((L:ℝ)+2)^6≤(2*l)^6 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (by exact_mod_cast hlg) 6
    have h := div_le_div_of_nonneg_left (pow_nonneg (by linarith : 0≤2*l) 6) (by positivity : 0<l*u) hlow
    exact (div_le_div_of_nonneg_right hlg' (sq_nonneg (L:ℝ))).trans (h.trans_eq (by
      change (2*l)^6/(l*(1/δ))=64*δ*l^5
      field_simp [show l≠0 by linarith]; ring))
end TFIMCKG

