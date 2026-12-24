module
public import TFIMCKG.DisorderedPathBridgeReconstruction
/-! Conditional fine interiors, indexed interval by interval between
prescribed sampled signs. The conditional law is exactly a product;
the variation cost is linear in the number of intervals and is charged
at the smaller equal-endpoint rate where appropriate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {S : Type*} [Fintype S]

theorem disordered_finiteProduct_sum {I : Type*} [Fintype I] [DecidableEq I] (f : I→S→ℝ) :
    (∑ s : I→S,∏ i,f i (s i))=∏ i,∑ x,f i x := by
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : I=>(Finset.univ:Finset S)) f).symm

theorem disorderedProductLaw_variation (n : ℕ) (p q : Fin n→S→ℝ)
    (hp : ∀ i x,0≤p i x) (hq : ∀ i x,0≤q i x)
    (hps : ∀ i,∑ x,p i x=1) (hqs : ∀ i,∑ x,q i x=1) :
    (∑ s : Fin n→S, |(∏ i,p i (s i))-(∏ i,q i (s i))|)≤
      ∑ i,∑ x,|p i x-q i x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P (v : Fin n→S) := ∏ i,p i.succ (v i)
    let Q (v : Fin n→S) := ∏ i,q i.succ (v i)
    let e : S×(Fin n→S)≃(Fin (n+1)→S) := Fin.consEquiv (fun _=>S)
    rw [← Fintype.sum_equiv e (fun x=>|(p 0 x.1)*P x.2-(q 0 x.1)*Q x.2|) _
      (fun x=>by simp [Fin.prod_univ_succ,e,P,Q])]
    rw [Fin.sum_univ_succ]
    have hpP (v) : 0≤P v := Finset.prod_nonneg (fun i _=>hp i.succ (v i))
    have hSP : ∑ w,P w=1 := by
      unfold P
      calc
        _ = ∏ i : Fin n,∑ x,p i.succ x :=
          disordered_finiteProduct_sum (fun (i:Fin n) (x:S)=>p i.succ x)
        _ = _ := by simp [hps]
    refine (disorderedBridge_tensor_variation (p 0) (q 0) P Q
      (hq 0) (hqs 0) hpP hSP).trans ?_
    apply add_le_add le_rfl
    exact ih (fun i=>p i.succ) (fun i=>q i.succ)
      (fun i=>hp i.succ) (fun i=>hq i.succ) (fun i=>hps i.succ) (fun i=>hqs i.succ)

def disorderedBridgeEndpointPartition (δ : ℝ) (n : ℕ) (a b : Bool) : ℝ :=
  transverseKernelFactor (((n:ℝ)+1)*δ) a b

def disorderedBridgeEndpointLaw (δ : ℝ) (n : ℕ) (a b : Bool) (w : Fin n→Bool) : ℝ :=
  disorderedBridgeWeight δ n a b w / disorderedBridgeEndpointPartition δ n a b

theorem disorderedBridgeEndpointPartition_pos (δ : ℝ) (hd : 0<δ) (n : ℕ) (a b : Bool) :
    0<disorderedBridgeEndpointPartition δ n a b := by
  unfold disorderedBridgeEndpointPartition transverseKernelFactor
  split
  · exact Real.cosh_pos _
  · exact Real.sinh_pos_iff.mpr (by positivity)

theorem disorderedBridgeEndpointLaw_nonneg (δ : ℝ) (hd : 0<δ) (n : ℕ) (a b : Bool) (w : Fin n→Bool) :
    0≤disorderedBridgeEndpointLaw δ n a b w :=
  div_nonneg (disorderedBridgeWeight_nonneg δ hd.le n a b w) (disorderedBridgeEndpointPartition_pos δ hd n a b).le

theorem disorderedBridgeEndpointLaw_sum (δ : ℝ) (hd : 0<δ) (n : ℕ) (a b : Bool) :
    ∑ w,disorderedBridgeEndpointLaw δ n a b w=1 := by
  unfold disorderedBridgeEndpointLaw
  rw [←Finset.sum_div,disorderedBridgeWeight_sum]
  exact div_self (disorderedBridgeEndpointPartition_pos δ hd n a b).ne'

def disorderedStructuredConditional (m n : ℕ) [NeZero m] (δ : ℝ) (σ : Fin m→Bool)
    (h : Fin m→(Fin n→Bool)→ℝ) (w : Fin m→(Fin n→Bool)) : ℝ :=
  ∏ j,disorderedBridgeWeight δ n (σ j) (σ (j+1)) (w j)*Real.exp (h j (w j))

def disorderedStructuredReference (m n : ℕ) [NeZero m] (δ : ℝ) (σ : Fin m→Bool)
    (w : Fin m→(Fin n→Bool)) : ℝ :=
  ∏ j,disorderedBridgeEndpointLaw δ n (σ j) (σ (j+1)) (w j)

def disorderedStructuredTiltedBridges (m n : ℕ) [NeZero m] (δ : ℝ) (σ : Fin m→Bool)
    (h : Fin m→(Fin n→Bool)→ℝ) (w : Fin m→(Fin n→Bool)) : ℝ :=
  ∏ j,disorderedBridgeTilt (disorderedBridgeEndpointLaw δ n (σ j) (σ (j+1))) (h j) (w j)

theorem disorderedStructuredConditional_eq_product (m n : ℕ) [NeZero m] (δ : ℝ) (hδ : 0<δ)
    (σ : Fin m→Bool) (h : Fin m→(Fin n→Bool)→ℝ) (w : Fin m→(Fin n→Bool)) :
    disorderedStructuredConditional m n δ σ h w / ∑ z,disorderedStructuredConditional m n δ σ h z =
      disorderedStructuredTiltedBridges m n δ σ h w := by
  unfold disorderedStructuredConditional disorderedStructuredTiltedBridges
  let f (j : Fin m) (z : Fin n→Bool) :=
    disorderedBridgeWeight δ n (σ j) (σ (j+1)) z*Real.exp (h j z)
  change (∏ j,f j (w j))/(∑ (z : Fin m → Fin n → Bool),∏ j,f j (z j)) = _
  have hf : (∑ (z : Fin m → Fin n → Bool),∏ j,f j (z j)) = ∏ j,∑ z,f j z :=
    disordered_finiteProduct_sum f
  rw [hf,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [f]
  let K := disorderedBridgeEndpointPartition δ n (σ j) (σ (j+1))
  have hK := (disorderedBridgeEndpointPartition_pos δ hδ n (σ j) (σ (j+1))).ne'
  unfold disorderedBridgeTilt disorderedBridgeNormalizer disorderedBridgeEndpointLaw
  change _ = ((disorderedBridgeWeight δ n (σ j) (σ (j+1)) (w j)/K)*Real.exp (h j (w j))) /
    ∑ z,(disorderedBridgeWeight δ n (σ j) (σ (j+1)) z/K)*Real.exp (h j z)
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
  rw [div_div_div_cancel_right₀ hK]

/-- Exact mixed-rate reconstruction: at equal endpoints pay a quadratic
fine-step-independent bound; at opposite endpoints pay the first-order
likelihood bound. -/
theorem disorderedStructuredBridgeVariation (m n : ℕ) [NeZero m] (δ : ℝ) (hδ : 0<δ)
    (σ : Fin m→Bool) (h : Fin m→(Fin n→Bool)→ℝ) (a : ℝ)
    (ha : 0≤a) (hh : ∀ j w,|h j w| ≤a) :
    (∑ w,|disorderedStructuredTiltedBridges m n δ σ h w-
        disorderedStructuredReference m n δ σ w|) ≤
      ∑ j, if σ j=σ (j+1) then (1+Real.exp (2*a))*(((n:ℝ)+1)*δ)^2
        else Real.exp (2*a)-1 := by
  let q (j : Fin m) := disorderedBridgeEndpointLaw δ n (σ j) (σ (j+1))
  let p (j : Fin m) := disorderedBridgeTilt (q j) (h j)
  have hq (j w) : 0≤q j w := disorderedBridgeEndpointLaw_nonneg δ hδ n _ _ w
  have hqs (j) : ∑ w,q j w=1 := disorderedBridgeEndpointLaw_sum δ hδ n _ _
  have hp (j w) : 0≤p j w := (mul_nonneg (Real.exp_pos _).le (hq j w)).trans
    (disorderedBridgeTilt_bounds (q j) (h j) a (hq j) (hqs j) (hh j) w).1
  have hps (j) : ∑ w,p j w=1 := disorderedBridgeTilt_sum _ _ a (hq j) (hqs j) (hh j)
  refine (disorderedProductLaw_variation m p q hp hq hps hqs).trans ?_
  apply Finset.sum_le_sum
  intro j _
  by_cases hσ : σ j=σ (j+1)
  · rw [ite_eq_left hσ]
    have hEq : q j=disorderedBridgeProb δ n (σ j) := by
      funext w
      simp [q,disorderedBridgeEndpointLaw,disorderedBridgeEndpointPartition,transverseKernelFactor,
        ← hσ,disorderedBridgeProb]
    unfold p
    rw [hEq]
    exact disorderedBridge_equal_tilt_error δ hδ.le n (σ j) (h j) a (hh j)
  · rw [ite_eq_right hσ]
    exact disorderedBridgeTilt_abs_sub_sum (q j) (h j) a ha (hq j) (hqs j) (hh j)

end TFIMCKG
