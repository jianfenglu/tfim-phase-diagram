module
public import TFIMCKG.Unconditional.Sharpness.GhostCut

/-! Finite ghost exploration with a cost independent of the number of slices.
The directly queried ghost edges keep coefficient one, which is needed
to recover linear response as the longitudinal field goes to zero. -/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E : Type} [Fintype V] [Fintype E]

/-- Covariances with the edge bits of a finite law. -/
def influence (μ : Law E) (f : (E → Bool) → ℝ) (i : E) : ℝ :=
  μ.cov f (Law.bit i)

theorem influence_nonneg (μ : Law E) (f : (E → Bool) → ℝ) (hf : 0 ≤ f) (hm : Monotone f) :
    0 ≤ influence μ f :=
  fun i => μ.cov_nonneg _ _ hf (Law.bit_nonneg i) hm (Law.bit_mono i)

theorem touch_avg (s d : E → V) (J : E → ℝ) (hp : ∀ e, 0 < J e)
    (o : V) (i : E) :
    fkFreeAverage s d J (touch s d o i) ≤
      fkFreeAverage s d J (reach s d o (s i)) + fkFreeAverage s d J (reach s d o (d i)) := by
  let μ := bonds s d J hp
  have h := μ.avg_mono (touch_le_sum s d o i)
  rw [Law.avg_add] at h
  exact h

theorem touch_avg_one (s d : E → V) (J : E → ℝ) (hp : ∀ e, 0 < J e)
    (o : V) (i : E) : fkFreeAverage s d J (touch s d o i) ≤ 1 := by
  let μ := bonds s d J hp
  exact (μ.avg_mono (touch_le s d o i)).trans_eq (μ.avg_const 1)

variable (s d : E → V) (M : ℕ)
variable {K g h P B : ℝ} (hK : 0 < K) (hg : 0 < g) (hh : 0 < h)

def ghostInfluence (hK : 0 < K) (hg : 0 < g) (hh : 0 < h) (u : V) :
    GhostTrotterEdge V E V M → ℝ :=
  influence (bonds (ghostTrotterSrc s id) (ghostTrotterDst d) _
    (ghost_strict M hK hg hh))
    (reach (ghostTrotterSrc s id) (ghostTrotterDst d) (.inr ()) (.inl (u,0)))

theorem ghostInfluence_nonneg (u : V) : 0 ≤ ghostInfluence s d M hK hg hh u :=
  influence_nonneg _ _ (reach_nonneg _ _ _ _) (reach_monotone ..)

theorem explore_ghost (u : V)
    (hB : ∀ (z : V) (t : Fin (M+1)),
      ghostTrotterMean M s d id (fun _ => K) (fun _ => h) g z t ≤ B) :
    let m := ghostTrotterMean M s d id (fun _ => K) (fun _ => h) g u 0
    let C := ghostInfluence s d M hK hg hh u
    m * (1-m) ≤ 2*B * ((∑ z, C (.inl (.inl z))) + (∑ z, C (.inl (.inr z)))) +
      ∑ z, C (.inr z) := by
  intro m C
  let S := ghostTrotterSrc (n := M) s id
  let D := ghostTrotterDst (n := M) (H := V) d
  let J := ghostTrotterStrength (V := V) (E := E) (H := V) M (fun _ => K) g (fun _ => h)
  have hj : ∀ i, 0 < J i := ghost_strict M hK hg hh
  have cn : 0 ≤ C := ghostInfluence_nonneg s d M hK hg hh u
  refine (cluster_osss S D (.inr ()) (.inl (u,0)) J hj).trans ?_
  rw [Fintype.sum_sum_type,← Fintype.sum_sum_type (fun z : GraphFKEdge V E M => C (.inl z))]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (cn _)
    refine (touch_avg S D J hj (.inr ()) (.inl i)).trans ?_
    rw [two_mul]
    exact add_le_add (hB (graphFKSrc s i).1 (graphFKSrc s i).2)
      (hB (graphFKDst d i).1 (graphFKDst d i).2)
  · exact sum_le_sum fun i _ => mul_le_of_le_one_left (cn _)
      (touch_avg_one S D J hj (.inr ()) (.inr i))

theorem time_one (u x : V) (t : Fin (M+1)) (hk : K ≤ P) (hv : h ≤ 1)
    (hdeg : ∀ x, (univ.filter (fun e => s e = x ∨ d e = x)).card ≤ 4) :
    let C := ghostInfluence s d M hK hg hh u
    C (.inl (.inr (x,t))) ≤
      2*g / ((M:ℝ)+1) * Real.exp (2 * (4*P + 1)) * ∑ j ∈ around s d M x, C j := by
  intro C
  let S := ghostTrotterSrc (n := M) s id
  let D := ghostTrotterDst (n := M) (H := V) d
  let J := ghostTrotterStrength (V := V) (E := E) (H := V) M (fun _ => K) g (fun _ => h)
  let f := reach S D (.inr ()) (.inl (u,0))
  have hj : ∀ i, 0 < J i := ghost_strict M hK hg hh
  have hn : 0 ≤ C := ghostInfluence_nonneg s d M hK hg hh u
  have hlocal (a b) (ha : orderedFKAllValue (around s d M x) false a)
      (hb : orderedFKAllValue (around s d M x) false b) :
      f ((S ⁻¹' column M x).piecewise a b) = f b := by
    exact if_congr (conn_splice (ghost_cut s d M x) ha hb
      (show (Sum.inr () : GhostTrotterVertex V M) ∉ column M x from id) (.inl (u,0))) rfl rfl
  have ht := cut_cov_le J hj (ghost_cut s d M x) (i := .inl (.inr (x,t)))
    (show ghostTrotterSrc s id (.inl (.inr (x,t))) ∈ column M x from rfl)
    f (reach_nonneg _ _ _ _) (reach_monotone ..) hlocal
  have hx : (∑ j ∈ around s d M x, J j) ≤ 4*P+1 := by
    rw [show J = _ from rfl,around_cost]
    refine add_le_add (mul_le_mul ?_ hk hK.le (by norm_num)) hv
    exact_mod_cast hdeg x
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => hn i))
  exact mul_le_mul (temporal_cost (fun _ : E => K) M g hg (x,t))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

theorem time_total (u : V) (hk : K ≤ P) (hv : h ≤ 1)
    (hdeg : ∀ x, (univ.filter (fun e => s e = x ∨ d e = x)).card ≤ 4) :
    let C := ghostInfluence s d M hK hg hh u
    (∑ z, C (.inl (.inr z))) ≤ 2*g * Real.exp (2 * (4*P + 1)) *
      (2 * (∑ z, C (.inl (.inl z))) + ∑ z, C (.inr z)) := by
  intro C
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (around_total s d M C (ghostInfluence_nonneg s d M hK hg hh u)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (sum_le_sum (s := univ) fun t _ => time_one s d M hK hg hh u x t hk hv hdeg).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

/-- A constant independent of the volume and the number of time slices. -/
def costFactor (P g : ℝ) : ℝ := 2 + 8*g * Real.exp (2 * (4*P + 1))

theorem ghost_budget (u : V) (hk : K ≤ P) (hv : h ≤ 1) (hb : 0 ≤ B)
    (hdeg : ∀ x, (univ.filter (fun e => s e = x ∨ d e = x)).card ≤ 4)
    (hB : ∀ (z : V) (t : Fin (M+1)),
      ghostTrotterMean M s d id (fun _ => K) (fun _ => h) g z t ≤ B) :
    let m := ghostTrotterMean M s d id (fun _ => K) (fun _ => h) g u 0
    let C := ghostInfluence s d M hK hg hh u
    m * (1-m) ≤ B * costFactor P g * (∑ z, C (.inl (.inl z))) +
      (1 + B * costFactor P g) * ∑ z, C (.inr z) := by
  intro m C
  have hn : 0 ≤ C := ghostInfluence_nonneg s d M hK hg hh u
  have hf : 0 ≤ ∑ z, C (.inr z) := sum_nonneg fun z _ => hn _
  refine (explore_ghost s d M hK hg hh u hB).trans ?_
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (time_total s d M hK hg hh u hk hv hdeg) _) (by positivity)) _) ?_
  let T := Real.exp (2 * (4*P + 1))
  let A := ∑ z, C (.inl (.inl z))
  let F := ∑ z, C (.inr z)
  change 2*B*(A+2*g*T*(2*A+F))+F ≤ B*(2+8*g*T)*A+(1+B*(2+8*g*T))*F
  have ht : 0 < T := Real.exp_pos _
  have hn' : 0 ≤ F := hf
  linarith only [show 0 ≤ (2 + 4*g*T)*B*F by positivity]

end TFIMCKG.Sharpness
