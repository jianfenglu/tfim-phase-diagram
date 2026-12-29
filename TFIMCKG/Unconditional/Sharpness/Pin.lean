module
public import TFIMCKG.Unconditional.Sharpness.Cut
public import TFIMCKG.OrderedFKPinSetMonotone
public import TFIMCKG.OrderedFKFaceContacts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
A mesh-uniform comparison for the effect of plus pins on a time column.
When all incident bridges are shut the column carries no information
about any exterior pin. The price of one time bond is of order 1/(M+1).
-/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)
variable (J : E → ℝ) (hJ : ∀ e, 0 < J e) (P : Set V)

def pinExcess (i : E) : ℝ :=
  orderedFKPinSetMean s d J P (Law.bit i) - fkFreeAverage s d J (Law.bit i)

include hJ in
theorem pin_cov (i : E) :
    let μ := bonds s d J hJ
    let f := fun a => orderedFKAllTrueColorProbability s d a P
    μ.cov f (Law.bit i) = μ.avg f * pinExcess s d J P i := by
  intro μ f
  have hp (a : E → Bool) : orderedFKPinSetRaw s d J P a = μ.w a * f a := by
    rw [orderedFKPinSetRaw_eq_pinned,orderedFKAllTrue_weight]
    have eq : (↑(univ.filter (· ∈ P)) : Set V) = P := by ext; simp
    rw [eq]
    rfl
  have hf (a : E → Bool) : 0 < f a := by unfold f orderedFKAllTrueColorProbability; positivity
  have hsum : 0 < ∑ a, μ.w a * f a :=
    sum_pos (fun a _ => mul_pos (μ.pos _) (hf a)) univ_nonempty
  change μ.avg (fun a => f a * Law.bit i a) - μ.avg f * μ.avg (Law.bit i) =
    μ.avg f * (orderedFKPinSetMean s d J P (Law.bit i) - μ.avg (Law.bit i))
  rw [mul_sub]
  congr 1
  simp only [Law.avg,orderedFKPinSetMean,hp,← mul_assoc]
  rw [div_mul_div_comm, mul_comm μ.total, mul_div_mul_left _ _ hsum.ne']

include hJ in
theorem pin_cut_le {H : Finset E} {R : Set V} (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
    {i : E} (hi : s i ∈ R) (hP : Disjoint P R) :
    pinExcess s d J P i ≤
      (1 - orderedFKOpenLower (J i)) * Real.exp (2 * ∑ e ∈ H, J e) *
        ∑ j ∈ H, pinExcess s d J P j := by
  let μ := bonds s d J hJ
  let f := fun a => orderedFKAllTrueColorProbability s d a P
  have hf (a : E → Bool) : 0 < f a := by unfold f orderedFKAllTrueColorProbability; positivity
  have hμ : 0 < μ.avg f :=
    div_pos (sum_pos (fun a _ => mul_pos (μ.pos _) (hf a)) univ_nonempty) μ.total_pos
  have h := cut_cov_le J hJ cut hi f (fun a => (hf a).le)
    (orderedFKAllTrueColorProbability_monotone s d P)
    (fun _ _ ha hb => plus_splice cut ha hb hP)
  have he (j : E) : (bonds s d J hJ).cov f (Law.bit j) = μ.avg f * pinExcess s d J P j :=
    pin_cov s d J hJ P j
  refine le_of_mul_le_mul_left ?_ hμ
  simp only [he, ← mul_sum] at h
  rw [mul_left_comm _ (μ.avg f)] at h
  exact h

omit [Fintype E] [Fintype V] in
theorem temporal_strict {z : ℝ} (hz : 0 < z) : 0 < trotterTemporalIsing z := by
  have ht : 0 < Real.tanh z := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hz) (Real.cosh_pos _)
  exact div_pos (neg_pos.mpr (Real.log_neg ht (Real.tanh_lt_one _))) (by norm_num)

omit [Fintype E] [Fintype V] in
theorem mesh_strict (hJ : ∀ e, 0 < J e) (M : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ i : GraphFKEdge V E M, 0 < graphFKCoupling M J g i := by
  rintro (⟨e,t⟩ | ⟨x,t⟩)
  · exact div_pos (hJ e) (by positivity)
  · exact temporal_strict (div_pos hg (by positivity))

omit [Fintype V] in
theorem incident_cut (M : ℕ) (x : V) :
    ∀ i ∉ orderedMeshIncidentCells s d M {x},
      graphFKSrc s i ∈ Prod.fst ⁻¹' ({x} : Set V) ↔
      graphFKDst d i ∈ Prod.fst ⁻¹' ({x} : Set V) := by
  rintro (⟨e,t⟩ | ⟨y,t⟩) h
  · have hn : ¬ (s e = x ∨ d e = x) := fun he => h
      (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simpa only [mem_singleton] using he⟩,
        mem_map.mpr ⟨t,mem_univ _,rfl⟩⟩)
    exact ⟨fun hs => (hn (.inl hs)).elim,fun hd => (hn (.inr hd)).elim⟩
  · exact Iff.rfl

omit [Fintype E] [Fintype V] in
theorem temporal_cost (M : ℕ) (g : ℝ) (hg : 0 < g) (z : GraphFKVertex V M) :
    1 - orderedFKOpenLower (graphFKCoupling M J g (.inr z)) ≤ 2*g/((M : ℝ)+1) := by
  rw [orderedFKOpenLower_temporal_rate M J g hg z]
  have hx := Real.add_one_le_exp (-2*g/((M:ℝ)+1))
  rw [neg_mul,neg_div] at hx ⊢
  linarith

omit [Fintype V] in
theorem incident_sum (M : ℕ) (x : V) (f : GraphFKEdge V E M → ℝ) :
    ∑ j ∈ orderedMeshIncidentCells s d M {x}, f j =
      ∑ e ∈ univ.filter (fun e => s e = x ∨ d e = x), ∑ t, f (.inl (e,t)) := by
  unfold orderedMeshIncidentCells
  rw [sum_biUnion (by
    intro e _ j _ h
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨t,_,ht⟩ := mem_map.mp hz
    obtain ⟨u,_,hu⟩ := mem_map.mp hz'
    exact h (congrArg Prod.fst (Sum.inl.inj (ht.trans hu.symm))))]
  simp only [mem_singleton,orderedMeshBridgeCells,sum_map]
  rfl

include hJ in
theorem pinExcess_nonneg (i : E) : 0 ≤ pinExcess s d J P i := by
  let μ := bonds s d J hJ
  let f := fun a => orderedFKAllTrueColorProbability s d a P
  have hf (a : E → Bool) : 0 < f a := by unfold f orderedFKAllTrueColorProbability; positivity
  have hμ : 0 < μ.avg f :=
    div_pos (sum_pos (fun a _ => mul_pos (μ.pos _) (hf a)) univ_nonempty) μ.total_pos
  refine nonneg_of_mul_nonneg_right ?_ hμ
  exact (μ.cov_nonneg _ _ (fun a => (hf a).le) (Law.bit_nonneg i)
    (orderedFKAllTrueColorProbability_monotone s d P) (Law.bit_mono i)).trans_eq (pin_cov s d J hJ P i)

include hJ in
theorem pin_temporal_le (M : ℕ) (g : ℝ) (hg : 0 < g) (x : V) (hx : x ∉ P) (t : Fin (M+1)) :
    let Δ := pinExcess (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (Prod.fst ⁻¹' P)
    Δ (.inr (x,t)) ≤ 2*g/((M:ℝ)+1) *
      Real.exp (2 * ∑ e ∈ univ.filter (fun e => s e = x ∨ d e = x), J e) *
      ∑ j ∈ orderedMeshIncidentCells s d M {x}, Δ j := by
  intro Δ
  have hp : Disjoint (Prod.fst ⁻¹' P : Set (GraphFKVertex V M)) (Prod.fst ⁻¹' ({x} : Set V)) := by
    refine Set.disjoint_left.mpr fun y hy hy' => hx ?_
    exact (show y.1 = x from hy') ▸ (show y.1 ∈ P from hy)
  have h := pin_cut_le _ _ _ (mesh_strict J hJ M hg) _ (incident_cut s d M x)
    (i := .inr (x,t)) (show (x,t) ∈ Prod.fst ⁻¹' ({x} : Set V) from rfl) hp
  rw [orderedMeshIncidentCells_sum] at h
  simp only [mem_singleton] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (temporal_cost J M g hg (x,t)) (Real.exp_pos _).le) ?_)
  exact sum_nonneg fun j _ => pinExcess_nonneg _ _ _ (mesh_strict J hJ M hg) _ j

include hJ in
theorem pin_temporal_sum_le (M : ℕ) (g : ℝ) (hg : 0 < g) (x : V) (hx : x ∉ P) :
    let Δ := pinExcess (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (Prod.fst ⁻¹' P)
    let I := univ.filter (fun e => s e = x ∨ d e = x)
    ∑ t, Δ (.inr (x,t)) ≤ 2*g * Real.exp (2 * ∑ e ∈ I, J e) *
      ∑ e ∈ I, ∑ t, Δ (.inl (e,t)) := by
  intro Δ I
  refine (sum_le_sum (s := univ) fun t _ => pin_temporal_le s d J hJ P M g hg x hx t).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,incident_sum]
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end TFIMCKG.Sharpness
