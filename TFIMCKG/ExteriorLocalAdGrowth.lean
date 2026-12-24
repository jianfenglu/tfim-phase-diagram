module
public import TFIMCKG.SpinRegionLightCone
public import Mathlib.Data.Nat.Factorial.Basic

/-! Volume-uniform connected-history estimate for actual TFIM iterated
commutators. A single local interaction in a nonzero history adds at
most one site; no global Hamiltonian norm is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorAd (Q : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ Q-LinearMap.mulRight ℂ Q

theorem exteriorAd_apply (Q A : Matrix n n ℂ) : exteriorAd Q A=Q*A-A*Q := rfl

theorem exterior_ascFactorial_mono {k l : ℕ} (hkl : k≤l) (m : ℕ) :
    k.ascFactorial m≤l.ascFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (Nat.add_le_add_right hkl _) ih

theorem exterior_spinCut_mono {s : Type*} [Fintype s] [DecidableEq s] {A B : Set s} (h : A⊆B) :
    spinCutAlgebra A≤spinCutAlgebra B := by
  apply Algebra.adjoin_mono
  rintro M ⟨x,hx,he⟩
  exact ⟨x,h hx,he⟩

set_option maxHeartbeats 2500000 in
theorem exterior_tfim_ad_growth (L : ℕ) (b : Boundary) (K g : ℝ) (m : ℕ)
    (W : Finset (Site L)) (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (W:Set _)) :
    ‖(exteriorAd (hamiltonian L b K g)^m) A‖≤
      (10 * max |K| |g|)^m*(W.card.ascFactorial m:ℝ)*‖A‖ := by
  classical
  let Q := hamiltonian L b K g
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hQ : (∑j,J j)=Q := by
    change (∑j,J j)=hamiltonian L b K g
    rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
    dsimp only [J,cutTermMatrix]; rw [add_comm]; congr 1; exact Finset.sum_attach _ _
  induction m generalizing W A with
  | zero => simp
  | succ m ih =>
    let D := (Finset.univ : Finset (CutTermLabel L b)).filter (fun j=>¬Disjoint (cutTermSupport j) W)
    let F (j : CutTermLabel L b) := J j*A-A*J j
    have hsum : exteriorAd Q A=∑j∈D,F j := by
      rw [exteriorAd_apply,←hQ,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply (Finset.sum_subset (Finset.subset_univ D) _).symm
      intro j _ hj
      have hd : Disjoint (cutTermSupport j) W := by simpa [D] using hj
      exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hd)
        (cutTerm_mem_support K g j) hA).eq
    have hf (j : CutTermLabel L b) (hj : j∈D) : F j∈spinCutAlgebra ((cutTermSupport j∪W : Finset _):Set _) := by
      let S : Set (Site L) := (cutTermSupport j∪W : Finset _)
      have he : (cutTermSupport j:Set _)⊆S := by intro x hx; exact Finset.mem_union_left _ hx
      have hs : (W:Set _)⊆S := by intro x hx; exact Finset.mem_union_right _ hx
      have h1 : J j∈spinCutAlgebra S := exterior_spinCut_mono he (cutTerm_mem_support K g j)
      have h2 : A∈spinCutAlgebra S := exterior_spinCut_mono hs hA
      exact (spinCutAlgebra S).sub_mem ((spinCutAlgebra S).mul_mem h1 h2) ((spinCutAlgebra S).mul_mem h2 h1)

    have hcard (j : CutTermLabel L b) (hj : j∈D) : (cutTermSupport j∪W).card≤W.card+1 := by
      have hI := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hj).2)
      have hU := Finset.card_union_add_card_inter (cutTermSupport j) W
      have hs := card_cutTermSupport_le_two j
      omega
    have hnorm (j : CutTermLabel L b) : ‖F j‖≤2*M*‖A‖ := by
      have h1 := (norm_mul_le (J j) A).trans (mul_le_mul_of_nonneg_right (cutTerm_norm_le K g j) (norm_nonneg _))
      have h2 := (norm_mul_le A (J j)).trans (mul_le_mul_of_nonneg_left (cutTerm_norm_le K g j) (norm_nonneg _))
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hp (j : CutTermLabel L b) (hj : j∈D) :
        ‖(exteriorAd Q^m) (F j)‖≤(10*M)^m * ((W.card+1).ascFactorial m:ℝ) * (2*M*‖A‖) := by
      have hi := ih (cutTermSupport j∪W) (F j) (hf j hj)
      apply hi.trans
      apply mul_le_mul _ (hnorm j) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast exterior_ascFactorial_mono (hcard j hj) m) (by positivity)
    change ‖(exteriorAd Q^(m+1)) A‖≤(10*M)^(m+1)*(W.card.ascFactorial (m+1):ℝ)*‖A‖
    rw [pow_succ,Module.End.mul_apply,hsum,map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑j∈D,(10*M)^m*((W.card+1).ascFactorial m:ℝ)*(2*M*‖A‖) :=
        Finset.sum_le_sum hp
      _=(D.card:ℝ)*((10*M)^m*((W.card+1).ascFactorial m:ℝ)*(2*M*‖A‖)) := by simp
      _≤(5*(W.card:ℝ))*((10*M)^m*((W.card+1).ascFactorial m:ℝ)*(2*M*‖A‖)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast tfim_incident_region_card b W) (by positivity)
      _=(10*M)^(m+1)*(W.card.ascFactorial (m+1):ℝ)*‖A‖ := by
        have hh : (W.card:ℝ)*((W.card+1).ascFactorial m:ℝ)=(W.card.ascFactorial (m+1):ℝ) := by
          exact_mod_cast (Nat.succ_ascFactorial W.card m).trans Nat.ascFactorial_succ.symm
        rw [←hh,pow_succ]
        ring

theorem exterior_tfim_single_ad_growth (L : ℕ) (b : Boundary) (K g : ℝ) (m : ℕ)
    (x : Site L) (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra ({x}:Set _)) :
    ‖(exteriorAd (hamiltonian L b K g)^m) A‖≤(10*max |K| |g|)^m*(m.factorial:ℝ)*‖A‖ := by
  simpa using exterior_tfim_ad_growth L b K g m {x} A (by simpa using hA)

end TFIMCKG
