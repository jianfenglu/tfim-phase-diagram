module
public import TFIMCKG.FilteredColumnExpansion

/-! Positive polynomial moment transfer for all physical columns, without
restricting to strictly local input operators. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pmMono {s : Type*} [Fintype s] [DecidableEq s] {S T : Set s} (h : S⊆T) : spinCutAlgebra S≤spinCutAlgebra T := by
  apply Algebra.adjoin_mono; rintro _ ⟨y,hy,hU⟩; exact ⟨y,h hy,hU⟩

omit [DecidableEq ι] in
/-- A p+6 moment produces an exact finite shell expansion with summable
(p+4)-weighted column norm. The exact terminating radius may depend on volume;
the constant in its norm bound does not. -/
theorem physicalColumnMoment_shell_expansion_uniform (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι], ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (A : ι→SpinCutMatrix (Site L)) (D : ℝ), PhysicalColumnMoment b x (p+6) A D →
    ∃ (N : ℕ) (V : ℕ→ι→SpinCutMatrix (Site L)),
      (∀ j, ∑ k∈Finset.range N,V k j=A j) ∧
      (∀ k j,V k j∈spinCutAlgebra ((spinLightConeBall b x (k+1)) : Set _)) ∧
      ∑ k∈Finset.range N,(1+((k+1:ℕ):ℝ))^(p+4)*‖regionalKrausColumn (V k)‖ ≤ C*D := by
  let f (k : ℕ) : ℝ := 1/(1+(k:ℝ))^2
  have hh : Summable f := by
    have hg := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).comp_injective Nat.succ_injective
    apply hg.congr
    intro k; dsimp only [Function.comp,f]; push_cast; ring
  have hf0 (k : ℕ) : 0≤f k := by dsimp [f]; positivity
  let B := (2:ℝ)^(p+4)*2
  let C := ∑' k,f k
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := tsum_nonneg hf0
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro ι _ L b x A D hD
  obtain ⟨hA,hAP⟩ := hD
  have hD₀ := (norm_nonneg _).trans hA
  obtain ⟨N,hN,huniv⟩ := spinLightConeBall_finishes b x
  choose P₀ hm₀ he₀ using hAP
  let P (k : ℕ) : ι→SpinCutMatrix (Site L) := if k=0 then fun _ => 0 else if k=N then A else P₀ k
  have hPz (j : ι) : P 0 j=0 := by simp [P]
  have hPN (j : ι) : P N j=A j := by simp [P,hN.ne']
  have hPM (k : ℕ) (j : ι) : P k j∈spinCutAlgebra ((spinLightConeBall b x k) : Set _) := by
    by_cases hz : k=0
    · subst k; rw [hPz]; exact (spinCutAlgebra _).zero_mem
    by_cases he : k=N
    · subst k; rw [hPN,huniv,Finset.coe_univ,fullSpinAlgebra_eq_top]; trivial
    · simpa only [P,ite_eq_right hz,ite_eq_right he] using hm₀ k j
  have hPE (k : ℕ) :
       (1+(k:ℝ))^(p+6)*‖regionalKrausColumn (P k)-regionalKrausColumn A‖≤D := by
    by_cases hz : k=0
    · subst k
      have e : regionalKrausColumn (P 0)=0 := by ext ⟨j,v⟩ w; change P 0 j v w=0; rw [hPz]; rfl
      simpa [e] using hA
    by_cases he : k=N
    · subst k
      have e : P N=A := funext hPN
      simp [e,hD₀]
    · change (1+(k:ℝ))^(p+6)*‖regionalKrausColumn (fun j=>P k j-A j)‖≤D
      simpa only [P,ite_eq_right hz,ite_eq_right he] using he₀ k
  let V k j := P (k+1) j-P k j
  have hV k j : V k j∈spinCutAlgebra ((spinLightConeBall b x (k+1)) : Set _) := by
    have hsub : (spinLightConeBall b x k : Set (Site L)) ⊆ (spinLightConeBall b x (k+1) : Set _) := fun y hy =>
      (mem_spinLightConeBall_iff_dist b x y (k+1)).mpr (((mem_spinLightConeBall_iff_dist b x y k).mp hy).trans_le (Nat.le_succ _))
    exact (spinCutAlgebra (↑(spinLightConeBall b x (k+1)) : Set (Site L))).sub_mem (hPM (k+1) j) (pmMono hsub (hPM k j))
  have hsum (u : ℕ) (j : ι) : ∑ k∈Finset.range u,V k j=P u j := by
    induction u with
    | zero => rw [Finset.sum_range_zero,hPz]
    | succ k ih => rw [Finset.sum_range_succ,ih]; dsimp only [V]; abel
  refine ⟨N,V,fun j => (hsum N j).trans (hPN j),hV,?_⟩
  have hp (k : ℕ) : (1+(k:ℝ))^(p+6)*‖regionalKrausColumn (V k)‖≤2*D := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (regionalKrausColumn (P (k+1))) (regionalKrausColumn A) (regionalKrausColumn (P k))
    rw [norm_sub_rev (regionalKrausColumn A)] at htri
    have hg : (1+(k:ℝ))^(p+6) ≤ (1+((k+1:ℕ):ℝ))^(p+6) := by gcongr; exact_mod_cast Nat.le_succ k
    change (1+(k:ℝ))^(p+6)*‖regionalKrausColumn (P (k+1))-regionalKrausColumn (P k)‖≤2*D
    apply (mul_le_mul_of_nonneg_left htri (by positivity)).trans
    rw [mul_add,two_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (hPE (k+1))) (hPE k)
  have hs (k : ℕ) : (1+((k+1:ℕ):ℝ))^(p+4)*‖regionalKrausColumn (V k)‖≤(B*D)*f k := by
    let z : ℝ := 1+(k:ℝ)
    have hz : 0<z := by dsimp [z]; positivity
    have he : (1+((k+1:ℕ):ℝ))^(p+4) ≤ (2*z)^(p+4) := by
      apply pow_le_pow_left₀ (by positivity); dsimp [z]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hK : z^(p+4)*‖regionalKrausColumn (V k)‖≤(2*D)/z^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
      calc
        _ = z^(p+6)*‖regionalKrausColumn (V k)‖ := by rw [show p+6=(p+4)+2 by omega,pow_add]; ring
        _ ≤ _ := hp k
    calc
      _ ≤ (2*z)^(p+4)*‖regionalKrausColumn (V k)‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ = (2:ℝ)^(p+4)*(z^(p+4)*‖regionalKrausColumn (V k)‖) := by rw [mul_pow,mul_assoc]
      _ ≤ (2:ℝ)^(p+4)*((2*D)/z^2) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by dsimp [B,f,z]; ring
  calc
    _ ≤ ∑ k∈Finset.range N,(B*D)*f k := Finset.sum_le_sum fun k _ => hs k
    _ = (B*D)*(∑ k∈Finset.range N,f k) := (Finset.mul_sum ..).symm
    _ ≤ (B*D)*C := mul_le_mul_of_nonneg_left (hh.sum_le_tsum _ (fun k _=>hf0 k)) (mul_nonneg hB hD₀)
    _ = _ := by ring


omit [DecidableEq ι] in
/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem physicalColumnMoment_shell_expansion (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (A : ι→SpinCutMatrix (Site L)) (D : ℝ), PhysicalColumnMoment b x (p+6) A D →
    ∃ (N : ℕ) (V : ℕ→ι→SpinCutMatrix (Site L)),
      (∀ j, ∑ k∈Finset.range N,V k j=A j) ∧
      (∀ k j,V k j∈spinCutAlgebra ((spinLightConeBall b x (k+1)) : Set _)) ∧
      ∑ k∈Finset.range N,(1+((k+1:ℕ):ℝ))^(p+4)*‖regionalKrausColumn (V k)‖ ≤ C*D := by
  obtain ⟨C,hC,h⟩ := physicalColumnMoment_shell_expansion_uniform p
  exact ⟨C,hC,h (ι:=ι)⟩

/-- Entropy-filtered moment theorem in physical column norms (Lemma 7.4 on
the dressed left matrices). The input is any global polynomially local
column, *not* an a priori shell expansion. Only six extra input moments are
lost in d=2. Output support is the actual spin algebra, and the time cost is
polynomial even at arbitrarily large modular times. -/
theorem tfim_entropyFilter_physical_moment_uniform (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (A : ι→SpinCutMatrix (Site L)) (D : ℝ), PhysicalColumnMoment b x (p+6) A D →
    ∀ t : ℝ, PhysicalColumnMoment b x p
      (fun j => entropyModularFilter (hamiltonian_isHermitian L b K g) (A j) t) (C*(1+|t|)^p*D) := by
  obtain ⟨F,hF,hdecomp⟩ := physicalColumnMoment_shell_expansion_uniform.{uR} p
  obtain ⟨G,hG,hlocal⟩ := tfim_filtered_expansion_power_uniform.{uR} K g p
  let T := 1+2025*(max |K| |g|)^2
  have hT : 0≤T := by dsimp [T]; positivity
  refine ⟨(T+G)*F,by positivity,?_⟩
  intro ι _ _ L b x A D hA t
  have hD : 0≤D := (norm_nonneg _).trans hA.1
  obtain ⟨N,V,hsum,hsupp,hW⟩ := hdecomp L b x A D hA
  let W := ∑ k∈Finset.range N,(1+((k+1:ℕ):ℝ))^(p+4)*‖regionalKrausColumn (V k)‖
  let h := hamiltonian_isHermitian L b K g
  let a := (1+|t|)^p
  have ha : 1≤a := one_le_pow₀ (by linarith [abs_nonneg t])
  have ha₀ : 0≤a := zero_le_one.trans ha
  constructor
  · have hh := tfim_filtered_expansion_norm K g p L b x (Finset.range N) (fun k => k+1) V hsupp t
    simp_rw [hsum] at hh
    apply hh.trans
    change T*W≤(T+G)*F*a*D
    calc
      _ ≤ T*(F*D) := mul_le_mul_of_nonneg_left hW hT
      _ ≤ (T+G)*(F*D) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG) (mul_nonneg hF hD)
      _ ≤ ((T+G)*(F*D))*a := le_mul_of_one_le_right (by positivity) ha
      _ = _ := by ring
  · intro r
    obtain ⟨P,hP⟩ := hlocal L b x r (Finset.range N) (fun k => k+1) V hsupp t
    simp_rw [hsum] at hP
    let S := spinLightConeBall b x r
    refine ⟨fun j => spinEmbedInterior S (P j),fun j => spinEmbedInterior_mem S (P j),hP.trans ?_⟩
    change G*a*W ≤ (T+G)*F*a*D
    calc
      _ ≤ G*a*(F*D) := mul_le_mul_of_nonneg_left hW (mul_nonneg hG ha₀)
      _ ≤ (T+G)*a*(F*D) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT) ha₀) (mul_nonneg hF hD)
      _ = _ := by ring

/-- Fixed-index specialization of the preceding rank-uniform theorem. -/
theorem tfim_entropyFilter_physical_moment (K g : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (A : ι→SpinCutMatrix (Site L)) (D : ℝ), PhysicalColumnMoment b x (p+6) A D →
    ∀ t : ℝ, PhysicalColumnMoment b x p
      (fun j => entropyModularFilter (hamiltonian_isHermitian L b K g) (A j) t) (C*(1+|t|)^p*D) := by
  obtain ⟨C,hC,h⟩ := tfim_entropyFilter_physical_moment_uniform K g p
  exact ⟨C,hC,h (ι:=ι)⟩

end TFIMCKG
