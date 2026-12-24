module
public import TFIMCKG.EntropyFlowUniformChannelCut
import all TFIMCKG.RegionalResidualLocality

/-! Same physical proof as the fixed-coupling result, with the constants
chosen once on the coupling box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder ComplexOrder CStarAlgebra Kronecker

set_option maxHeartbeats 1400000 in
theorem entropyFlow_uniform_raw_residual_localization (M clock : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (r₀ : ℕ), 2≤r₀ →
    ∀ (o : SpinCutMatrix (Site L)), o∈spinCutAlgebra ((spinLightConeBall b x r₀) : Set (Site L)) →
    let Φ j := (regionalResidualChannel b K g clock x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let O := regionalResidualIterate Φ o
    ∀j, ∃ P : ℕ→SpinCutMatrix (Site L), ∀ r : ℕ, regionalResidualCore θ clock r₀ j ≤ r →
       P r∈spinCutAlgebra ((spinLightConeBall b x r) : Set (Site L)) ∧
       ‖P r‖≤‖o‖ ∧ ‖O j-P r‖≤C*‖o‖*Real.exp (-(θ/8)*(r:ℝ)) := by
  obtain ⟨θ,C,hθ,hC,hcut⟩ := entropyFlow_uniform_contractive_channel_cut M hM
  let a := θ/8
  have ha : 0<a := div_pos hθ (by norm_num)
  let f (n : ℕ) := (n:ℝ)*Real.exp (-a*(n:ℝ))
  have hsum : Summable f := by simpa [f] using Real.summable_pow_mul_exp_neg_nat_mul 1 ha
  have hnon (n) : 0≤f n := by dsimp only [f]; positivity
  let W := 4*Real.sqrt (2*C)
  let V := ∑' n,f n
  have hw : 0≤W := by dsimp only [W]; positivity
  have hv : 0≤V := tsum_nonneg hnon
  refine ⟨θ,W*V,hθ,mul_nonneg hw hv,?_⟩
  intro K g hKg L b x r₀ hr₀ o ho Φ O j
  let R := regionalExpansionScale r₀
  let s := regionalClockRadius θ clock (R j)
  have hsr := (regionalClockRadius_controls θ clock hθ (R j)).1
  have hR := (regionalExpansionScale_strictMono r₀ hr₀).monotone
  have hrj : r₀≤R j := hR (Nat.zero_le j)
  have hjs := (regionalExpansionScale_lower r₀ hr₀ j).trans hsr
  classical
  have hAll (r : ℕ) (hr : regionalResidualCore θ clock r₀ j≤r) :
      ∃ P : SpinCutMatrix (Site L), P∈spinCutAlgebra ((spinLightConeBall b x r) : Set (Site L)) ∧
      ‖P‖≤‖o‖ ∧ ‖O j-P‖≤W*V*‖o‖*Real.exp (-a*(r:ℝ)) := by
    let S := spinLightConeBall b x r
    have hr' : 4*(s+1)<r := hr
    let d := W*Real.exp (-(θ/4)*(r:ℝ))
    have hd : 0≤d := mul_nonneg hw (Real.exp_pos _).le
    have ih (k : ℕ) : k≤j → ∃ P : SpinCutMatrix (Site L), P∈spinCutAlgebra (S : Set (Site L)) ∧
      ‖P‖≤‖o‖ ∧ ‖O k-P‖≤(k:ℝ)*d*‖o‖ := by
      induction k with
      | zero=>
        intro _
        exact ⟨o,rslMono b x (hrj.trans (hsr.trans (by omega))) ho,le_rfl,by simp [O,regionalResidualIterate]⟩
      | succ k ih=>
        intro hk
        obtain ⟨P,hP,hU,hE⟩ := ih (by omega)
        let B := spinLightConeBall b x (R k)
        let t := Real.exp (clock*(1+((R k):ℝ))^4)
        have ht : 0≤t := (Real.exp_pos _).le
        have hs : R k≤s := (hR (by omega)).trans hsr
        have hB (y : Site L) (hy : y∈B) : y∈spinLightConeBall b x s :=
          (mem_spinLightConeBall_iff_dist b x y s).mpr (((mem_spinLightConeBall_iff_dist b x y (R k)).mp hy).trans_le hs)
        have hc := (regionalClockRadius_controls θ clock hθ (R k)).2.2 L b x
        have hκ : t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) := by
          apply hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ hθ.le))
          exact_mod_cast regionalClockRadius_mono θ clock hθ (hR (by omega : k≤j))
        obtain ⟨Δ,_,hΔ,hmem,herr⟩ := hcut K g hKg L b B S (r-s) (by omega)
          (fun y hy =>spin_anchor_contains_subball b x s r (by omega) (hB y hy)) t ht
        have hδ := regional_sqrt_clock_tail hθ hC hr' hκ
        have hE' : ‖Φ k P-entropyKrausChannel Δ P‖≤d*‖o‖ := by
          apply (herr P).trans
          exact mul_le_mul ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ)≤4)).trans_eq (by dsimp only [d,W]; ring)) hU (norm_nonneg _) hd
        refine ⟨entropyKrausChannel Δ P,hmem P hP,(hΔ P).trans hU,?_⟩
        have he : ‖Φ k (O k)-Φ k P‖≤(k:ℝ)*d*‖o‖ := by
          change ‖(regionalResidualChannel b K g clock x r₀ k) (O k) -
            (regionalResidualChannel b K g clock x r₀ k) P‖≤_
          rw [←map_sub]; exact (regionalResidualChannel_norm b K g clock x r₀ k _).trans hE
        calc
          _ ≤ ‖Φ k (O k)-Φ k P‖+‖Φ k P-entropyKrausChannel Δ P‖ := norm_sub_le_norm_sub_add_norm_sub .. 
          _ ≤ _ := add_le_add he hE'
          _ = _ := by push_cast; ring
    obtain ⟨P,hP,hU,hE⟩ := ih j le_rfl
    have hrj' : (j:ℝ)≤(r:ℝ) := by exact_mod_cast (show j≤r by omega)
    have hV : (r:ℝ)*Real.exp (-a*(r:ℝ))≤V := by simpa only [Finset.sum_singleton] using hsum.sum_le_tsum ({r} : Finset ℕ) (fun k _=>hnon k)
    have he : Real.exp (-(θ/4)*(r:ℝ))=Real.exp (-a*(r:ℝ))*Real.exp (-a*(r:ℝ)) := by
      rw [←Real.exp_add]; congr 1; dsimp only [a]; ring
    refine ⟨P,hP,hU,hE.trans ?_⟩
    calc
      _ ≤ (r:ℝ)*d*‖o‖ := by gcongr
      _ = W*((r:ℝ)*Real.exp (-a*(r:ℝ)))*‖o‖*Real.exp (-a*(r:ℝ)) := by dsimp only [d]; rw [he]; ring
      _ ≤ _ := by gcongr
  refine ⟨fun r=>if hr : regionalResidualCore θ clock r₀ j≤r then (hAll r hr).choose else 0,?_⟩
  intro r hr
  simpa only [dite_eq_left hr] using (hAll r hr).choose_spec


end TFIMCKG
