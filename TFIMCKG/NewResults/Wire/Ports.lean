module

public import TFIMCKG.NewResults.Local.Shell
import TFIMCKG.NewResults.Anchor.Flat
import TFIMCKG.NewResults.Charge.Rods
import TFIMCKG.NewResults.Load.EdgeSet
import TFIMCKG.OrderedFKMarkedMeshUpper

/-!
# Expected boundary counts for encounter boxes

Appendix J.9.3, p. 140, L5389. A donor edge is present in the parity
graph or in the independent reserve. A pointwise bound on the number
of encounters by twice the number of occupied boundary labels then gives
an expectation bound uniform in the mesh.
-/

public section
namespace TFIMCKG.Wire
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] (s d : E → V) {J : E → ℝ}

/-- Each of the two ways of occupying one label costs at most its tanh weight. -/
theorem donorMass_edge_le (hJ : 0 ≤ J) (e : E) :
    donorMass s d J (fun U => U e = true) ≤ 4 * J e := by
  have hp := sum_cycleMass_pos s d J
  have hQ : orderedMeasuredEventMass (cycleMass s d J) (fun Q => Q e = true) /
      (∑ Q, cycleMass s d J Q) ≤ Real.tanh (J e) := by
    simpa using cycleMass_contains_le s d hJ {e}
  have hr : orderedMeasuredEventMass (reserveWeight J) (fun ω => ω e = true) =
      Real.tanh (J e)^2 := by
    simpa using reserveWeight_on_set J {e}
  have ht : Real.tanh (J e) ∈ Set.Icc (0:ℝ) 1 := tanh_mem_Icc_of_nonneg hJ e
  have hs : Real.tanh (J e)^2 ≤ Real.tanh (J e) := by
    rw [sq]
    exact mul_le_of_le_one_right ht.1 ht.2
  refine le_trans (b := orderedMeasuredEventMass (cycleMass s d J) (fun Q => Q e = true) /
    (∑ Q, cycleMass s d J Q) + Real.tanh (J e)^2) ?_ ?_
  · rw [donorMass,div_add' _ _ _ hp.ne',Finset.mul_sum,orderedMeasuredEventMass,
      ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Q _ => ?_) hp.le
    cases he : Q e with
    | true =>
      simp only [Pi.sup_apply,he,Bool.max_eq_or,Bool.true_or,↓reduceIte,mul_one,sum_reserveWeight]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (cycleMass_nonneg _ _ _ hJ Q))
    | false =>
      simp only [Pi.sup_apply,he,Bool.max_eq_or,Bool.false_or,Bool.false_eq_true,↓reduceIte,zero_add]
      rw [mul_comm (Real.tanh (J e)^2),← hr,orderedMeasuredEventMass]
      apply le_of_eq
      apply congrArg (cycleMass s d J Q * ·)
      exact Finset.sum_congr rfl fun ω _ => by cases ω e <;> simp
  · linarith only [hQ,hs,orderedFK_tanh_le_twice (show 0 ≤ J e from hJ e)]

omit [Fintype V] in
/-- Count tests in the same donor sample before taking the average. -/
theorem sum_donorMass_eq_card {I : Type} (T : Finset I) (J : E → ℝ)
    (A : I → (E → Bool) → Prop) :
    ∑ i ∈ T, donorMass s d J (A i) =
      (∑ t, ((T.filter fun i => A i (t.1 ⊔ t.2)).card : ℝ) * jointDonorWeight s d J t) /
        ∑ t, jointDonorWeight s d J t := by
  simp_rw [donorMass_eq_joint,orderedMeasuredEventMass]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

variable [Fintype I]

/-- A deterministic count against a list of open labels implies a bound
by the sum of the couplings on that list. -/
theorem sum_donorMass_le_of_count {T : Type} (hJ : 0 ≤ J) (L : Finset T) (f : T → E)
    (A : I → (E → Bool) → Prop)
    (h : ∀ U, (Finset.univ.filter (fun i => A i U)).card ≤
      2 * (L.filter (fun t => U (f t) = true)).card) :
    ∑ i, donorMass s d J (A i) ≤ 8 * ∑ t ∈ L, J (f t) := by
  let B (t : T) (U : E → Bool) := U (f t) = true
  calc
    _ ≤ 2 * ∑ t ∈ L, donorMass s d J (B t) := by
      rw [sum_donorMass_eq_card,sum_donorMass_eq_card,← mul_div_assoc,Finset.mul_sum]
      have hn := jointDonorWeight_nonneg s d J hJ
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => ?_)
        (Finset.sum_nonneg fun t _ => hn t)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hn t)
      rw [Finset.filter_congr_decidable L (fun i => (t.1 ⊔ t.2) (f i) = true)]
      exact_mod_cast h (t.1 ⊔ t.2)
    _ ≤ 2 * ∑ t ∈ L, 4 * J (f t) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => donorMass_edge_le s d hJ (f t))
        (by norm_num)
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc]; norm_num

/-- On a spatial boundary the mesh denominator cancels the number of
possible times of each crossing. -/
theorem sum_donorMass_ports_le (M : ℕ) {g K : ℝ} (hg : 0 < g) (_hK : 0 ≤ K)
    (hJ : 0 ≤ J) (S : Finset E) (hS : ∀ e ∈ S, J e ≤ K)
    (A : I → (GraphFKEdge V E M → Bool) → Prop)
    (h : ∀ U, (Finset.univ.filter (fun i => A i U)).card ≤
      2 * ((S ×ˢ Finset.univ).filter (fun p : E × Fin (M+1) => U (.inl p) = true)).card) :
    ∑ i, donorMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (A i) ≤
      8 * K * S.card := by
  refine le_trans (sum_donorMass_le_of_count (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling_nonneg M J g hg hJ) (S ×ˢ Finset.univ) Sum.inl A h) ?_
  rw [Finset.sum_product,mul_assoc (8:ℝ),mul_comm K]
  simp only [graphFKCoupling,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (↑(M+1:ℕ):ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S J K hS

end TFIMCKG.Wire
