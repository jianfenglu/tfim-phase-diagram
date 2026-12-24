module
public import TFIMCKG.SpinInteriorTensor

/-! Explicit normalized Pauli/Weyl expansion on the interior register.
The signs are the finite Walsh characters on the longitudinal basis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {s : Type*} [Fintype s] [DecidableEq s]

def exteriorSpinXor (a u : SpinConfig s) : SpinConfig s := fun x => a x ^^ u x

def exteriorWalsh (b u : SpinConfig s) : ℂ :=
  ∏ x, if b x then (spin (u x):ℂ) else 1

theorem exterior_walsh_spin_sq (b : Bool) : (spin b:ℂ)*(spin b:ℂ)=1 := by
  cases b <;> norm_num [spin]

theorem exterior_walsh_self (b u : SpinConfig s) :
    exteriorWalsh b u * exteriorWalsh b u = 1 := by
  unfold exteriorWalsh
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro x _
  cases hb : b x <;> simp [hb,exterior_walsh_spin_sq]

theorem exterior_walsh_norm (b u : SpinConfig s) : ‖exteriorWalsh b u‖=1 := by
  have h := congrArg norm (exterior_walsh_self b u)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (exteriorWalsh b u)]

theorem exterior_walsh_flip_pair (b u v : SpinConfig s) (x : s) (hx : u x≠v x) :
    exteriorWalsh (flip x b) u * exteriorWalsh (flip x b) v =
      -(exteriorWalsh b u * exteriorWalsh b v) := by
  classical
  unfold exteriorWalsh
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib,
    ←Finset.mul_prod_erase _ _ (Finset.mem_univ x),←Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  rw [flip_apply_same]
  have he :
      (∏ y ∈ Finset.univ.erase x,
        ((if flip x b y then (spin (u y):ℂ) else 1)*(if flip x b y then (spin (v y):ℂ) else 1))) =
      ∏ y ∈ Finset.univ.erase x,
        ((if b y then (spin (u y):ℂ) else 1)*(if b y then (spin (v y):ℂ) else 1)) := by
    apply Finset.prod_congr rfl
    intro y hy
    rw [flip_apply_ne (Finset.ne_of_mem_erase hy)]
  rw [he]
  cases hu : u x <;> cases hv : v x <;> cases hb : b x <;> simp_all [spin]

def exteriorFlipEquiv (x : s) : SpinConfig s ≃ SpinConfig s :=
  {toFun:=flip x, invFun:=flip x,left_inv:=flip_flip x,right_inv:=flip_flip x}

theorem exterior_walsh_pair_sum (u v : SpinConfig s) :
    (∑ b : SpinConfig s, exteriorWalsh b u * exteriorWalsh b v) =
      if u=v then (Fintype.card (SpinConfig s):ℂ) else 0 := by
  classical
  by_cases h : u=v
  · subst v
    simp [exterior_walsh_self]
  · have hx : ∃x, u x≠v x := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨x,hx⟩ := hx
    let F (b : SpinConfig s) := exteriorWalsh b u * exteriorWalsh b v
    have h₁ := (exteriorFlipEquiv x).sum_comp F
    have h₂ (b : SpinConfig s) : F ((exteriorFlipEquiv x) b) = -F b :=
      exterior_walsh_flip_pair b u v x hx
    simp_rw [h₂,Finset.sum_neg_distrib] at h₁
    rw [if_neg h]
    change ∑ b, F b = 0
    linear_combination (-1/2:ℂ)*h₁

theorem exterior_spin_xor_relation (a u v : SpinConfig s) :
    u=exteriorSpinXor a v ↔ a=exteriorSpinXor u v := by
  constructor <;> intro h <;> funext x <;> have he := congrFun h x <;>
    simp only [exteriorSpinXor] at he ⊢ <;> cases ha:a x <;> cases hu:u x <;> cases hv:v x <;> simp_all

def exteriorWeyl (a b : SpinConfig s) : SpinCutMatrix s :=
  fun u v => if u=exteriorSpinXor a v then exteriorWalsh b v else 0

def exteriorWeylCoefficient (A : SpinCutMatrix s) (a b : SpinConfig s) : ℂ :=
  (Fintype.card (SpinConfig s):ℂ)⁻¹ *
    ∑ v : SpinConfig s, exteriorWalsh b v * A (exteriorSpinXor a v) v

theorem exterior_weyl_expansion (A : SpinCutMatrix s) :
    A = ∑ a : SpinConfig s,∑ b : SpinConfig s, exteriorWeylCoefficient A a b • exteriorWeyl a b := by
  classical
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,exteriorWeyl]
  let a₀ := exteriorSpinXor u v
  have h : u=exteriorSpinXor a₀ v := (exterior_spin_xor_relation a₀ u v).mpr rfl
  conv_rhs =>
    rw [Finset.sum_eq_single a₀ (fun a _ ha=>by
      have hh : ¬ u=exteriorSpinXor a v := fun he => ha ((exterior_spin_xor_relation a u v).mp he)
      simp only [if_neg hh,mul_zero,Finset.sum_const_zero]) (by simp)]
  simp only [if_pos h]
  simp only [exteriorWeylCoefficient,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  have hi (w : SpinConfig s) :
     (∑ b : SpinConfig s, (Fintype.card (SpinConfig s):ℂ)⁻¹ *
        (exteriorWalsh b w * (A (exteriorSpinXor a₀ w) w * exteriorWalsh b v))) =
     (Fintype.card (SpinConfig s):ℂ)⁻¹*A (exteriorSpinXor a₀ w) w*
       (if w=v then (Fintype.card (SpinConfig s):ℂ) else 0) := by
    rw [←exterior_walsh_pair_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hi]
  rw [Finset.sum_eq_single v]
  · rw [if_pos rfl,←h]
    have hn : (Fintype.card (SpinConfig s):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · intro w _ hw
    simp [hw]
  · simp

theorem exterior_spectral_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖≤‖A‖ := by
  let x : EuclideanSpace ℂ n := PiLp.single 2 j (1:ℂ)
  have h := PiLp.norm_apply_le (p:=2) ((EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)) i
  have hx : ‖x‖ = 1 := by simp [x,PiLp.norm_single]
  have he : ((EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)) i = A i j := by
    change (A *ᵥ (fun k => (PiLp.single (β:=fun _ : n => ℂ) 2 j (1:ℂ)) k)) i = _
    simp [Matrix.mulVec, dotProduct,PiLp.single_apply,Finset.mul_sum,eq_comm]
  rw [he] at h
  exact h.trans (by simpa only [hx,mul_one] using A.l2_opNorm_mulVec x)

theorem exterior_weyl_coefficient_norm (A : SpinCutMatrix s) (a b : SpinConfig s) :
    ‖exteriorWeylCoefficient A a b‖≤‖A‖ := by
  have hc : 0<(Fintype.card (SpinConfig s):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold exteriorWeylCoefficient
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ v : SpinConfig s, exteriorWalsh b v * A (exteriorSpinXor a v) v‖≤
      (Fintype.card (SpinConfig s):ℝ)*‖A‖ := by
    apply (norm_sum_le _ _).trans
    rw [show (Fintype.card (SpinConfig s):ℝ)*‖A‖ = ∑ _v : SpinConfig s, ‖A‖ by
      simp [Finset.sum_const,nsmul_eq_mul]]
    exact Finset.sum_le_sum fun v _=>by rw [norm_mul,exterior_walsh_norm,one_mul];exact exterior_spectral_entry_le A _ _
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])

end TFIMCKG
