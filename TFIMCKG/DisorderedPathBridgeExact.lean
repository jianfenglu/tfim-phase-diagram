module
public import TFIMCKG.DisorderedPathBridgeLikelihood
public import TFIMCKG.OrderedTrotterSeam
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! A fine time bridge retains the exact zero-field return partition.
The no-flip probability is at least sech of the physical interval, with
a mesh-independent quadratic defect for equal endpoints. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

def disorderedSingleSpinTransfer (t : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of (transverseKernelFactor t)

theorem disorderedSingleSpinTransfer_add (u v : ℝ) :
    disorderedSingleSpinTransfer u * disorderedSingleSpinTransfer v =
      disorderedSingleSpinTransfer (u+v) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,Fintype.sum_bool,disorderedSingleSpinTransfer,transverseKernelFactor,
      Real.cosh_add,Real.sinh_add] <;> ring

theorem disorderedSingleSpinTransfer_pow (t : ℝ) (N : ℕ) :
    disorderedSingleSpinTransfer t^N = disorderedSingleSpinTransfer ((N:ℝ)*t) := by
  induction N with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    ext a b
    by_cases h : a=b <;> simp [disorderedSingleSpinTransfer,transverseKernelFactor,Matrix.one_apply,h]
  | succ n ih =>
    rw [pow_succ,ih,disorderedSingleSpinTransfer_add,Nat.cast_succ]
    congr 1
    ring

def disorderedBridgeWeight (δ : ℝ) (n : ℕ) (s t : Bool) (w : Fin n→Bool) : ℝ :=
  matrixPathWeight (disorderedSingleSpinTransfer δ) n s t w

theorem disorderedBridgeWeight_sum (δ : ℝ) (n : ℕ) (s t : Bool) :
    (∑ w : Fin n→Bool,disorderedBridgeWeight δ n s t w) =
      transverseKernelFactor (((n:ℝ)+1)*δ) s t := by
  change (∑ w, matrixPathWeight (disorderedSingleSpinTransfer δ) n s t w)=_
  rw [←matrix_pow_apply_eq_sum_paths,disorderedSingleSpinTransfer_pow]
  simp [disorderedSingleSpinTransfer,Nat.cast_add,Nat.cast_one]

theorem disorderedBridgeWeight_nonneg (δ : ℝ) (hδ : 0≤δ) (n : ℕ)
    (s t : Bool) (w : Fin n→Bool) :
    0≤disorderedBridgeWeight δ n s t w := by
  have hK (a b : Bool) : 0≤disorderedSingleSpinTransfer δ a b := by
    unfold disorderedSingleSpinTransfer transverseKernelFactor
    change 0≤(if a=b then Real.cosh δ else Real.sinh δ)
    split
    · exact (Real.cosh_pos _).le
    · exact Real.sinh_nonneg_iff.mpr hδ
  unfold disorderedBridgeWeight
  induction n generalizing s with
  | zero => exact hK s t
  | succ n ih => exact mul_nonneg (hK s (w 0)) (ih (w 0) (Fin.tail w))

theorem disorderedBridgeWeight_const (δ : ℝ) (n : ℕ) (s : Bool) :
    disorderedBridgeWeight δ n s s (fun _=>s) = Real.cosh δ^(n+1) := by
  unfold disorderedBridgeWeight
  induction n with
  | zero => simp [matrixPathWeight,disorderedSingleSpinTransfer,transverseKernelFactor]
  | succ n ih =>
    rw [matrixPathWeight,show disorderedSingleSpinTransfer δ s s=Real.cosh δ by
      simp [disorderedSingleSpinTransfer,transverseKernelFactor]]
    change Real.cosh δ * matrixPathWeight (disorderedSingleSpinTransfer δ) n s s (fun _=>s) = _
    rw [ih]
    rw [←pow_succ']

def disorderedBridgeProb (δ : ℝ) (n : ℕ) (s : Bool) (w : Fin n→Bool) : ℝ :=
  disorderedBridgeWeight δ n s s w / Real.cosh (((n:ℝ)+1)*δ)

theorem disorderedBridgeProb_sum (δ : ℝ) (n : ℕ) (s : Bool) :
    (∑ w : Fin n→Bool,disorderedBridgeProb δ n s w)=1 := by
  unfold disorderedBridgeProb
  rw [←Finset.sum_div,disorderedBridgeWeight_sum]
  simp only [transverseKernelFactor,ite_true]
  exact div_self (Real.cosh_pos _).ne'

theorem disorderedBridgeProb_nonneg (δ : ℝ) (hδ : 0≤δ) (n : ℕ) (s : Bool) (w : Fin n→Bool) :
    0≤disorderedBridgeProb δ n s w :=
  div_nonneg (disorderedBridgeWeight_nonneg δ hδ n s s w) (Real.cosh_pos _).le

theorem disordered_sinh_le_mul_cosh {x : ℝ} (hx : 0≤x) :
    Real.sinh x ≤ x*Real.cosh x := by
  let F (s : ℝ) := s*Real.cosh s-Real.sinh s
  have hd (s : ℝ) : HasDerivAt F (s*Real.sinh s) s := by
    convert (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)) using 1
    · rfl
    · simp
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _=> (hd s).continuousAt.continuousWithinAt)
      (fun s _=> (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs=>by
        rw [(hd s).deriv]
        have hs' : 0≤s := (interior_subset hs)
        exact mul_nonneg hs' (Real.sinh_nonneg_iff.mpr hs'))
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [F] at h
  simp only [zero_mul,Real.sinh_zero,sub_zero] at h
  exact sub_nonneg.mp h

theorem disordered_sech_defect_le_half_sq {x : ℝ} (hx : 0≤x) :
    1-(Real.cosh x)⁻¹ ≤ x^2/2 := by
  let y := x/2
  have hY : 0≤y := by dsimp [y]; positivity
  have heq : x=2*y := by dsimp [y]; ring
  have hid := Real.cosh_sq_sub_sinh_sq y
  have hC : Real.cosh x = 1+2*Real.sinh y^2 := by
    rw [heq,Real.cosh_two_mul]
    linarith
  have hl : 0≤Real.sinh y := Real.sinh_nonneg_iff.mpr hY
  have hh := disordered_sinh_le_mul_cosh hY
  have hs : Real.sinh y^2 ≤ (y*Real.cosh y)^2 := by
    exact pow_le_pow_left₀ hl hh 2
  have hC' : Real.cosh y^2≤Real.cosh x := by rw [hC]; linarith only [hid,sq_nonneg (Real.sinh y)]
  have hcp : 0<Real.cosh x := Real.cosh_pos _
  have hf : Real.sinh y^2 ≤ y^2*Real.cosh x := calc
    _ ≤ (y*Real.cosh y)^2 := hs
    _ = y^2*Real.cosh y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
  rw [show 1-(Real.cosh x)⁻¹ = (Real.cosh x-1)/Real.cosh x by field_simp]
  apply (div_le_iff₀ hcp).mpr
  rw [show Real.cosh x-1=2*Real.sinh y^2 by linarith only [hC],heq]
  have H : 2*(Real.sinh y)^2≤ 2*(y^2*Real.cosh (2*y)) := by rw [←heq]; linarith only [hf]
  nlinarith only [H]

/-- Equal endpoints: the constant interior trajectory has complement of
probability at most half the square of the physical integrated field. -/
theorem disorderedBridgeProb_off_const_le (δ : ℝ) (hδ : 0≤δ) (n : ℕ) (s : Bool) :
    (∑ w ∈ Finset.univ.erase (fun _ : Fin n=>s),disorderedBridgeProb δ n s w) ≤
      ((((n:ℝ)+1)*δ)^2)/2 := by
  let q := disorderedBridgeProb δ n s
  let c : Fin n→Bool := fun _=>s
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n→Bool)) q (Finset.mem_univ c)
  rw [disorderedBridgeProb_sum] at hsum
  have hq : (Real.cosh (((n:ℝ)+1)*δ))⁻¹ ≤ q c := by
    unfold q c disorderedBridgeProb
    rw [disorderedBridgeWeight_const]
    rw [←one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (Real.one_le_cosh _)) (Real.cosh_pos _).le
  have hh := disordered_sech_defect_le_half_sq (show 0≤((n:ℝ)+1)*δ by positivity)
  change (∑ w∈Finset.univ.erase c,q w) ≤ _
  linarith only [hsum,hq,hh]

theorem disorderedBridge_equal_tilt_error (δ : ℝ) (hδ : 0≤δ) (n : ℕ) (s : Bool)
    (h : (Fin n→Bool)→ℝ) (a : ℝ) (hh : ∀ w,|h w|≤a) :
    (∑ w,|disorderedBridgeTilt (disorderedBridgeProb δ n s) h w-
      disorderedBridgeProb δ n s w|) ≤
      (1+Real.exp (2*a))*(((n:ℝ)+1)*δ)^2 := by
  have h0 := disorderedBridgeTilt_abs_sub_sum_atom_complement (disorderedBridgeProb δ n s) h a
    (disorderedBridgeProb_nonneg δ hδ n s) (disorderedBridgeProb_sum δ n s)
    hh (fun _ : Fin n=>s)
  have h1 := disorderedBridgeProb_off_const_le δ hδ n s
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),disorderedBridgeProb_sum] at h1
  refine h0.trans ((mul_le_mul_of_nonneg_left h1
    (by positivity : 0≤2*(1+Real.exp (2*a)))).trans_eq ?_)
  ring

end TFIMCKG
