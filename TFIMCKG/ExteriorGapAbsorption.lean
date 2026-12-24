module
public import TFIMCKG.ProductNumberExpectation
public import TFIMCKG.TransportHeatVector
public import TFIMCKG.SpinBallGrowth
public import TFIMCKG.GaussianExactGap

/-! The last absorption in Appendix A Proposition 6.2. This module does
not assume a gap: it converts a squared localized projection/filter
bound into the original global generator comparison, with coefficient
4 times the heat time and the actual finite-volume ball overlap. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

theorem exterior_gap_absorb_filter_projection
    (D P : ι→V→+V) (E : V→ℝ) (t B : ℝ) (ht : 0≤t)
    (hD : ∀ i v,‖D i v‖≤‖v‖)
    (hLoss : ∀v,(∑ i,‖v-P i v‖^2)≤t*B*E v)
    (hSmall : ∀v,(∑ i,‖D i (P i v)‖^2)≤(1/4:ℝ)*(∑ i,‖D i v‖^2)) :
    ∀v,(∑ i,‖D i v‖^2)≤4*t*B*E v := by
  intro v
  have hrow (i : ι) : ‖D i v‖^2≤2*‖v-P i v‖^2+2*‖D i (P i v)‖^2 := by
    have he : D i v=D i (v-P i v)+D i (P i v) := by rw [map_sub,sub_add_cancel]
    have hn : ‖D i v‖≤‖v-P i v‖+‖D i (P i v)‖ :=
      calc
        _ = ‖D i (v-P i v)+D i (P i v)‖ := congrArg norm he
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hD i _) le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hsq,sq_nonneg (‖v-P i v‖-‖D i (P i v)‖)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hrow i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  linarith only [hsum,hLoss v,hSmall v]

/-- The overlap factor (2R+1)^2 comes from actual finite open or periodic
balls and graph-distance symmetry; no volume factor occurs. -/
theorem exterior_gap_spatial_overlap {L : ℕ} (b : Boundary) (R : ℕ)
    (e : Site L→ℝ) (he : ∀x,0≤e x) :
    (∑ i : Site L,∑ x∈spinLightConeBall b i R,e x)≤
      (((2*R+1)^2:ℕ):ℝ)*(∑ x : Site L,e x) := by
  classical
  have hf (i : Site L) :
      (∑ x∈spinLightConeBall b i R,e x)=∑ x : Site L,if x∈spinLightConeBall b i R then e x else 0 := by
    have h : Finset.univ.filter (fun x : Site L=>x∈spinLightConeBall b i R)=spinLightConeBall b i R := by ext x; simp
    rw [←Finset.sum_filter,h]
  simp_rw [hf]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hmem (i : Site L) :
      x∈spinLightConeBall b i R ↔ i∈spinLightConeBall b x R := by
    simp only [mem_spinLightConeBall_iff_dist,SimpleGraph.dist_comm (u:=i) (v:=x)]
  simp_rw [hmem]
  rw [←Finset.sum_filter]
  have hf' : Finset.univ.filter (fun i : Site L=>i∈spinLightConeBall b x R)=spinLightConeBall b x R := by ext i; simp
  rw [hf',Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_spinLightConeBall_le_square b x R) (he x)

end TFIMCKG
