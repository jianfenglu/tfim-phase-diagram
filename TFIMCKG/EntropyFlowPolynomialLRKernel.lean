module
public import TFIMCKG.ExteriorLRFlowBall

/-! Rank-independent polynomial weights for the true entropy flow.
Power 16 over shells pays the two-dimensional anchor count, leaves a
power 12 convolution kernel and hence a power eight exterior tail. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators

def entropyFlowLRWeight (p : ℕ) (r : ℝ) : ℝ := 1/(1+r)^p

theorem entropyFlowLRWeight_nonneg (p : ℕ) (r : ℝ) (hr : 0≤r) :
    0≤entropyFlowLRWeight p r := by unfold entropyFlowLRWeight; positivity

theorem entropyFlowLRWeight_antitone (p : ℕ) {r s : ℝ} (hr : 0≤r) (h : r≤s) :
    entropyFlowLRWeight p s≤entropyFlowLRWeight p r := by
  unfold entropyFlowLRWeight
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (show 1+r≤1+s by linarith) p)

theorem entropyFlowLRWeight_exponent (p q : ℕ) (r : ℝ) (hr : 0≤r) (h : p≤q) :
    entropyFlowLRWeight q r≤entropyFlowLRWeight p r := by
  unfold entropyFlowLRWeight
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_right hr) h)

private theorem entropyFlowLRWeight_half (p : ℕ) (r x : ℝ) (hr : 0≤r) (hx : 0≤x)
    (h : r≤2*x) : entropyFlowLRWeight p x≤(2:ℝ)^p*entropyFlowLRWeight p r := by
  unfold entropyFlowLRWeight
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul,mul_pow] using
    pow_le_pow_left₀ (show 0≤1+r by positivity) (show 1+r≤2*(1+x) by linarith) p

theorem entropyFlowLR_weight_convolution {ι : Type*} [Fintype ι]
    (d : ι→ι→ℝ) (P : ℝ)
    (hpos : ∀x y,0≤d x y) (hsymm : ∀x y,d x y=d y x)
    (htri : ∀x y z,d x y≤d x z+d z y)
    (hP : ∀u,(∑ v,exteriorLRPoly (d u v))≤P) (u v : ι) :
    (∑ z,entropyFlowLRWeight 12 (d u z)*entropyFlowLRWeight 12 (d z v))≤
      ((2:ℝ)^13*P)*entropyFlowLRWeight 12 (d u v) := by
  let f := entropyFlowLRWeight 12
  let A := f (d u v)
  have hA : 0≤A := entropyFlowLRWeight_nonneg _ _ (hpos u v)
  have hn (u v : ι) : 0≤f (d u v) := entropyFlowLRWeight_nonneg _ _ (hpos u v)
  have h₄ (u v : ι) : f (d u v)≤exteriorLRPoly (d u v) :=
    entropyFlowLRWeight_exponent 4 12 _ (hpos u v) (by norm_num)
  have hLeft : (∑z,f (d u z))≤P := (Finset.sum_le_sum fun z _=>h₄ u z).trans (hP u)
  have hRight : (∑z,f (d z v))≤P := by
    simp_rw [hsymm _ v]
    exact (Finset.sum_le_sum fun z _=>h₄ v z).trans (hP v)
  have h (z : ι) : f (d u z)*f (d z v)≤((2:ℝ)^12*A)*(f (d u z)+f (d z v)) := by
    by_cases hx : d u v≤2*d u z
    · exact (mul_le_mul_of_nonneg_right (entropyFlowLRWeight_half 12 _ _ (hpos u v) (hpos u z) hx)
        (hn z v)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn u z)) (by positivity))
    · have hy : d u v≤2*d z v := by linarith only [htri u v z,lt_of_not_ge hx]
      rw [mul_comm (f (d u z))]
      exact (mul_le_mul_of_nonneg_right (entropyFlowLRWeight_half 12 _ _ (hpos u v) (hpos z v) hy)
        (hn u z)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn z v)) (by positivity))
  calc
    _ ≤ ∑z,((2:ℝ)^12*A)*(f (d u z)+f (d z v)) := Finset.sum_le_sum fun z _=>h z
    _ = ((2:ℝ)^12*A)*((∑z,f (d u z))+(∑z,f (d z v))) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ ((2:ℝ)^12*A)*(P+P) := mul_le_mul_of_nonneg_left (add_le_add hLeft hRight) (by positivity)
    _ = _ := by change _=((2:ℝ)^13*P)*A; ring

theorem entropyFlowLR_exterior_mass {L : ℕ} (b : Boundary) (X : Finset (Site L)) (l : ℕ)
    (P : ℝ) (hP : ∀u : Site L,(∑ v,exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ))≤P) :
    let S := exteriorLRSpinNeighborhood b X l
    (∑u∈X,∑v∈Sᶜ,entropyFlowLRWeight 12 ((tfimCutGraph L b).dist u v:ℝ))≤
      (X.card:ℝ)*P*entropyFlowLRWeight 8 (l:ℝ) := by
  classical
  intro S
  let d (u v : Site L) := ((tfimCutGraph L b).dist u v:ℝ)
  let A := entropyFlowLRWeight 8 (l:ℝ)
  have hA : 0≤A := entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _)
  have h (u : Site L) (hu : u∈X) : (∑v∈Sᶜ,entropyFlowLRWeight 12 (d u v))≤P*A := by
    calc
      _ ≤ ∑v∈Sᶜ,A*exteriorLRPoly (d u v) := by
        apply Finset.sum_le_sum
        intro v hv
        have hn : l≤(tfimCutGraph L b).dist u v := by
          by_contra! hh
          exact (Finset.mem_compl.mp hv) (Finset.mem_biUnion.mpr
            ⟨u,hu,(mem_spinLightConeBall_iff_dist b u v l).mpr hh⟩)
        have hle : (l:ℝ)≤d u v := by dsimp [d]; exact_mod_cast hn
        calc
          _ = entropyFlowLRWeight 8 (d u v)*exteriorLRPoly (d u v) := by
            unfold entropyFlowLRWeight exteriorLRPoly
            have hz : 1+d u v≠0 := by dsimp [d]; positivity
            rw [show (12:ℕ)=8+4 by decide,pow_add]
            field_simp [hz]
          _ ≤ _ := mul_le_mul_of_nonneg_right (entropyFlowLRWeight_antitone _ (Nat.cast_nonneg _) hle)
            (exterior_lr_poly_nonneg _ (Nat.cast_nonneg _))
      _ = A*(∑v∈Sᶜ,exteriorLRPoly (d u v)) := by rw [Finset.mul_sum]
      _ ≤ A*P := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _=>exterior_lr_poly_nonneg _ (Nat.cast_nonneg _))).trans (hP u)
      _ = P*A := mul_comm _ _
  calc
    _ ≤ ∑ _u∈X,P*A := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

private theorem entropyFlowLR_shell_payment (r l : ℝ) (hr : 0≤r) (hl : 0≤l)
    (h : r≤2*l) :
    (2*l+1)^2*entropyFlowLRWeight 16 l≤
      (2:ℝ)^14*entropyFlowLRWeight 12 r*entropyFlowLRWeight 2 l := by
  unfold entropyFlowLRWeight
  have h1 : 0<1+l := by positivity
  have h2 : 0<1+r := by positivity
  have hpow₁ := pow_le_pow_left₀ (show 0≤2*l+1 by positivity) (show 2*l+1≤2*(1+l) by linarith) 2
  have hpow₂ := pow_le_pow_left₀ (show 0≤1+r by positivity) (show 1+r≤2*(1+l) by linarith) 12
  have hp := mul_le_mul hpow₁ hpow₂ (by positivity) (by positivity)
  rw [show (16:ℕ)=14+2 by decide,pow_add]
  apply (mul_le_mul_iff_left₀ (show 0<(1+r)^12*((1+l)^14*(1+l)^2) by positivity)).mp
  calc
    _ = (2*l+1)^2*(1+r)^12 := by field_simp [h1.ne',h2.ne']
    _ ≤ (2*(1+l))^2*(2*(1+l))^12 := hp
    _ = _ := by field_simp [h1.ne',h2.ne']

theorem entropyFlowLR_uniform_shell_budget :
    ∃ D : ℝ,0≤D ∧ ∀ N : ℕ, (∑l∈Finset.range N,entropyFlowLRWeight 2 (l:ℝ))≤D := by
  have hsum : Summable (fun l : ℕ=>entropyFlowLRWeight 2 (l:ℝ)) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1<(2:ℕ))
    have h' := (summable_nat_add_iff 1).mpr h
    simpa [entropyFlowLRWeight,Nat.cast_add,add_comm] using h'
  exact ⟨_,tsum_nonneg (fun l=>entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg l)),
    fun N=>hsum.sum_le_tsum _ (fun l _=>entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg l))⟩

theorem entropyFlowLR_shell_kernel_bound {L : ℕ} (b : Boundary)
    {q : Type*} [Fintype q] (i : q→Site L) (m N : ℕ)
    (hMult : ∀x,(Finset.univ.filter (fun a:q=>i a=x)).card≤m)
    (J : q→ℕ→ℝ) (J₀ D : ℝ) (hJ₀ : 0≤J₀)
    (hJ : ∀a l,J a l≤J₀*entropyFlowLRWeight 16 (l:ℝ))
    (hPaid : (∑l∈Finset.range N,entropyFlowLRWeight 2 (l:ℝ))≤D) (u v : Site L) :
    (∑l∈Finset.range N,∑a,if u∈spinLightConeBall b (i a) l ∧
      v∈spinLightConeBall b (i a) l then J a l else 0)≤
      ((m:ℝ)*J₀*(2:ℝ)^14*D)*entropyFlowLRWeight 12 ((tfimCutGraph L b).dist u v:ℝ) := by
  classical
  let r := ((tfimCutGraph L b).dist u v:ℝ)
  let F := entropyFlowLRWeight 12 r
  let g (l : ℕ) := entropyFlowLRWeight 2 (l:ℝ)
  have hr : 0≤r := Nat.cast_nonneg _
  have hF : 0≤F := entropyFlowLRWeight_nonneg _ _ hr
  have hdom (l : ℕ) :
      (∑a,if u∈spinLightConeBall b (i a) l ∧ v∈spinLightConeBall b (i a) l then J a l else 0)≤
        ((m:ℝ)*J₀*(2:ℝ)^14*F)*g l := by
    let A := Finset.univ.filter (fun a:q=>u∈spinLightConeBall b (i a) l ∧
      v∈spinLightConeBall b (i a) l)
    rw [←Finset.sum_filter]
    change (∑a∈A,J a l)≤_
    by_cases he : A.Nonempty
    · obtain ⟨z,hz⟩ := he
      have hh := (Finset.mem_filter.mp hz).2
      have hd : r≤2*(l:ℝ) := by
        unfold r
        exact_mod_cast exterior_lr_spin_shell_pair_geometry b (i z) u v l hh.1 hh.2
      have hn : (A.card:ℝ)≤(m:ℝ)*(2*(l:ℝ)+1)^2 := by
        unfold A
        exact_mod_cast exterior_lr_spin_shell_pair_count b i m hMult u v l
      calc
        _ ≤ ∑_a∈A,J₀*entropyFlowLRWeight 16 (l:ℝ) := Finset.sum_le_sum (fun a _=>hJ a l)
        _ = (A.card:ℝ)*(J₀*entropyFlowLRWeight 16 (l:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ((m:ℝ)*(2*(l:ℝ)+1)^2)*(J₀*entropyFlowLRWeight 16 (l:ℝ)) :=
          mul_le_mul_of_nonneg_right hn (mul_nonneg hJ₀ (entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _)))
        _ = ((m:ℝ)*J₀)*((2*(l:ℝ)+1)^2*entropyFlowLRWeight 16 (l:ℝ)) := by ring
        _ ≤ ((m:ℝ)*J₀)*((2:ℝ)^14*F*g l) :=
          mul_le_mul_of_nonneg_left (entropyFlowLR_shell_payment r (l:ℝ) hr (Nat.cast_nonneg _) hd) (by positivity)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
      have hg : 0≤g l := entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _)
      positivity
  calc
    _ ≤ ∑l∈Finset.range N,((m:ℝ)*J₀*(2:ℝ)^14*F)*g l := Finset.sum_le_sum fun l _=>hdom l
    _ = ((m:ℝ)*J₀*(2:ℝ)^14*F)*(∑l∈Finset.range N,g l) := by rw [Finset.mul_sum]
    _ ≤ ((m:ℝ)*J₀*(2:ℝ)^14*F)*D := mul_le_mul_of_nonneg_left hPaid (by positivity)
    _ = _ := by change _=((m:ℝ)*J₀*(2:ℝ)^14*D)*F; ring

end TFIMCKG
