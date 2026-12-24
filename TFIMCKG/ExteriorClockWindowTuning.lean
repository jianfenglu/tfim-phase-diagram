module
public import TFIMCKG.ExteriorAllLocalClock

/-! Deterministic choices of frequency and time windows. They reduce the
two additive errors to the literal tolerance and preserve linear log-size
growth of the Gaussian cutoff. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

def exteriorClockSize (N : ℕ) (ζ : ℝ) : ℝ :=
  1+(N:ℝ)+Real.log (1/ζ)

def exteriorClockTunedW (N : ℕ) (K g ζ : ℝ) : ℝ :=
  (2/exteriorProposalRadius K g) *
    Real.log (max 1 (exteriorClockTailConstant K g)*(4*Real.exp 1*((N:ℝ)+1)*(4:ℝ)^N)/ζ)

def exteriorClockTunedw (N : ℕ) (K g ζ : ℝ) : ℝ :=
  ζ / (4*(4:ℝ)^N*(1+10*max |K| |g| *(N:ℝ)))

def exteriorClockLinearW (K g : ℝ) : ℝ :=
  (2/exteriorProposalRadius K g) *
    (3+Real.log (max 1 (exteriorClockTailConstant K g))+Real.log 4)

theorem exterior_clockSize_props (N : ℕ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    1≤exteriorClockSize N ζ ∧ (N:ℝ)≤exteriorClockSize N ζ ∧ 0≤Real.log (1/ζ) := by
  have hl : 0≤Real.log (1/ζ) := Real.log_nonneg ((le_div_iff₀ hζ).mpr (by simpa))
  unfold exteriorClockSize
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) N],by linarith,hl⟩

theorem exterior_clockTunedw_bounds (N : ℕ) (K g : ℝ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    0<exteriorClockTunedw N K g ζ ∧ exteriorClockTunedw N K g ζ≤1 := by
  let A := 10*max |K| |g| *(N:ℝ)
  have hA : 0≤A := by unfold A;positivity
  have hP : (1:ℝ)≤4^N := one_le_pow₀ (by norm_num)
  have hD : 1≤4*(4:ℝ)^N*(1+A) := by nlinarith only [mul_nonneg (by positivity : 0≤(4:ℝ)^N) hA,hP]
  exact ⟨div_pos hζ (zero_lt_one.trans_le hD),
    (div_le_one (zero_lt_one.trans_le hD)).mpr (hζ₁.trans hD)⟩

theorem exterior_clockTunedW_cutoff (N : ℕ) (K g : ℝ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    0≤exteriorClockTunedW N K g ζ ∧
      exteriorClockTruncError K g (exteriorClockTunedW N K g ζ)≤
        ζ/(4*Real.exp 1*((N:ℝ)+1)*(4:ℝ)^N) := by
  let s := exteriorProposalRadius K g
  let T := max 1 (exteriorClockTailConstant K g)
  let P := 4*Real.exp 1*((N:ℝ)+1)*(4:ℝ)^N
  let W := exteriorClockTunedW N K g ζ
  have hs : 0<s := exteriorProposalRadius_pos K g
  have hT : 1≤T := le_max_left _ _
  have hP : 1≤P := by
    have h₁ : 1≤(4:ℝ)*Real.exp 1 := by linarith only [Real.one_le_exp (by norm_num : 0≤(1:ℝ))]
    have h₂ : 1≤(N:ℝ)+1 := le_add_of_nonneg_left (by positivity)
    have h₃ : (1:ℝ)≤4^N := one_le_pow₀ (by norm_num)
    unfold P
    exact h₁.trans ((le_mul_of_one_le_right (by positivity) h₂).trans
      (le_mul_of_one_le_right (by positivity) h₃))
  have hD : 1≤T*P/ζ := (le_div_iff₀ hζ).mpr (by
    rw [one_mul]
    exact hζ₁.trans (hT.trans (le_mul_of_one_le_right (by positivity) hP)))
  have hW : 0≤W := mul_nonneg (div_nonneg (by norm_num) hs.le) (Real.log_nonneg hD)
  refine ⟨hW,?_⟩
  have he : -(s/2)*W = -Real.log (T*P/ζ) := by
    unfold W exteriorClockTunedW
    change -(s/2)*(2/s*Real.log (T*P/ζ))=_
    field_simp [hs.ne']
  unfold exteriorClockTruncError
  change exteriorClockTailConstant K g*Real.exp (-(s/2)*W) ≤ ζ/P
  rw [he,Real.exp_neg,Real.exp_log (zero_lt_one.trans_le hD)]
  apply (mul_le_mul_of_nonneg_right (le_max_right 1 (exteriorClockTailConstant K g)) (by positivity)).trans_eq
  field_simp [hζ.ne',ne_of_gt (zero_lt_one.trans_le hT),ne_of_gt (zero_lt_one.trans_le hP)]
  rfl

theorem exterior_clockTunedW_linear (N : ℕ) (K g : ℝ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    exteriorClockTunedW N K g ζ ≤ exteriorClockLinearW K g*exteriorClockSize N ζ := by
  let L := Real.log (max 1 (exteriorClockTailConstant K g))
  let s := exteriorProposalRadius K g
  let S := exteriorClockSize N ζ
  let P := Real.log 4
  have hs : 0<s := exteriorProposalRadius_pos K g
  obtain ⟨hS,hNS,hζL⟩ := exterior_clockSize_props N hζ hζ₁
  have hL : 0≤L := Real.log_nonneg (le_max_left _ _)
  have hP : 0≤P := Real.log_nonneg (by norm_num)
  have hmax : 0<max 1 (exteriorClockTailConstant K g) := zero_lt_one.trans_le (le_max_left _ _)
  have hln : Real.log ((N:ℝ)+1)≤(N:ℝ) := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0<(N:ℝ)+1)
  have he : Real.log (max 1 (exteriorClockTailConstant K g)*
      (4*Real.exp 1*((N:ℝ)+1)*(4:ℝ)^N)/ζ) =
      L+P+1+Real.log ((N:ℝ)+1)+(N:ℝ)*P+Real.log (1/ζ) := by
    rw [Real.log_div (mul_ne_zero hmax.ne' (by positivity)) hζ.ne',
      Real.log_mul hmax.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (Real.exp_ne_zero _),
      Real.log_exp,Real.log_pow,one_div,Real.log_inv]
    dsimp only [L,P]
    ring
  unfold exteriorClockTunedW exteriorClockLinearW
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hs.le)
  change L+P+1+Real.log ((N:ℝ)+1)+(N:ℝ)*P+Real.log (1/ζ)≤(3+L+P)*S
  have hRem : 0≤S - 1 - (N:ℝ) := by dsimp [S,exteriorClockSize];linarith
  have hE : Real.log (1/ζ)≤S := by dsimp [S,exteriorClockSize];linarith [Nat.cast_nonneg (α:=ℝ) N]
  nlinarith only [hln,hS,hNS,hE,mul_nonneg hL (sub_nonneg.mpr (show 1≤S from hS)),
    mul_nonneg hP hRem]

theorem exterior_clockTuned_error (N : ℕ) (K g : ℝ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    (4:ℝ)^N*(2*exteriorClockWordError N K g
      (exteriorClockTunedW N K g ζ) (exteriorClockTunedw N K g ζ)) ≤ ζ := by
  let W := exteriorClockTunedW N K g ζ
  let w := exteriorClockTunedw N K g ζ
  let ε := exteriorClockTruncError K g W
  let P := (4:ℝ)^N
  let M := 10*max |K| |g| *(N:ℝ)
  have hε : 0≤ε := exterior_clockTruncError_nonneg K g W
  have hM : 0≤M := by unfold M;positivity
  have hP : 0<P := by unfold P;positivity
  have hP₁ : 1≤P := one_le_pow₀ (by norm_num)
  have hεB := (exterior_clockTunedW_cutoff N K g hζ hζ₁).2
  have h₀ : (ε*((N:ℝ)+1))* (4*Real.exp 1*P) ≤ ζ := by
    have h := (le_div_iff₀ (by positivity : 0<4*Real.exp 1*((N:ℝ)+1)*(4:ℝ)^N)).mp hεB
    exact (show (ε*((N:ℝ)+1))*(4*Real.exp 1*P)=_ by unfold P;ring).le.trans h
  have ht : (N:ℝ)*ε ≤ ε*((N:ℝ)+1) := by nlinarith only [hε]
  have htx : ((N:ℝ)*ε)*(4*Real.exp 1*P)≤ζ :=
    (mul_le_mul_of_nonneg_right ht (by positivity)).trans h₀
  have hE : 1≤4*Real.exp 1*P := by
    have h₁ : 1≤(4:ℝ)*Real.exp 1 := by linarith only [Real.one_le_exp (by norm_num : 0≤(1:ℝ))]
    exact h₁.trans (le_mul_of_one_le_right (by positivity) hP₁)
  have hsmall : (N:ℝ)*ε≤1 :=
    ((le_mul_of_one_le_right (by positivity : 0≤(N:ℝ)*ε) hE).trans htx).trans hζ₁
  have hpow : (1+ε)^N≤Real.exp 1 := by
    calc
      _ ≤ (Real.exp ε)^N := pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ε) _
      _ = Real.exp ((N:ℝ)*ε) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsmall
  have htrunc : (N:ℝ)*ε*(1+ε)^N ≤ ζ/(4*P) := by
    apply (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    apply (le_div_iff₀ (by positivity)).mpr
    convert htx using 1 <;> ring
  have htime : M*w≤ζ/(4*P) := by
    have hD : 0<4*P*(1+M) := by positivity
    change M*(ζ/(4*P*(1+M)))≤ζ/(4*P)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    have hprod : (ζ/(4*P))*(4*P*(1+M))=ζ*(1+M) := by field_simp
    rw [hprod]
    nlinarith [hζ]
  change P*(2*((N:ℝ)*ε*(1+ε)^N+M*w))≤ζ
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add htrunc htime) (by norm_num : 0≤(2:ℝ))) hP.le
  apply h.trans_eq
  field_simp
  <;> norm_num

end TFIMCKG
