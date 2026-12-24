module
public import TFIMCKG.ProductExcitationCounting
public import Mathlib.Analysis.PSeries

/-! The number-operator bound in product excitation coordinates. Partition
by distance to the nearest excitation; thin shells suffice in d=2. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {L : ℕ} {σ τ : Type*} [Fintype σ] [Fintype τ]

def excitationStack (A : Site L→Matrix τ σ ℂ) (y : Site L→σ→ℂ) : EuclideanSpace ℂ (Site L×τ) :=
  WithLp.toLp 2 fun z=>(A z.1).mulVec (y z.1) z.2

theorem excitationStack_sq (A : Site L→Matrix τ σ ℂ) (y : Site L→σ→ℂ) :
    ‖excitationStack A y‖^2=∑ x,excitationVectorMass ((A x).mulVec (y x)) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]; rfl

private theorem pnBallMono (b : Boundary) (x : Site L) {i j : ℕ} (h : i≤j) :
    spinLightConeBall b x i⊆spinLightConeBall b x j := by
  intro y hy; exact (mem_spinLightConeBall_iff_dist b x y j).mpr (((mem_spinLightConeBall_iff_dist b x y i).mp hy).trans_le h)

private theorem pnUniformEnd (b : Boundary) : ∃ N : ℕ,∀x : Site L,spinLightConeBall b x N=Finset.univ := by
  classical
  choose r hr he using (spinLightConeBall_finishes (L:=L) b)
  refine ⟨Finset.univ.sup r,?_⟩
  intro x; apply Finset.eq_univ_of_forall; intro z
  apply (pnBallMono b x (Finset.le_sup (f:=r) (Finset.mem_univ x)))
  rw [he x]; exact Finset.mem_univ _

private theorem pnSummable : Summable (fun k : ℕ=>3/(1+(k:ℝ))^3) := by
  have h : Summable (fun k : ℕ=>1/(k:ℝ)^3) := Real.summable_one_div_nat_pow.mpr (by decide)
  apply (((summable_nat_add_iff 1).mpr h).mul_left 3).congr
  intro n; push_cast; rw [add_comm (n:ℝ) 1]; ring

/-- One constant for all volumes and all output/Kraus ranks. The
smallness hypothesis is on the locally vacuum subspaces, a consequence of
the tensor approximation in ProductVacuumColumn. -/
theorem productNumber_bound_of_nearVac :
    ∃ D : ℝ, 0≤D ∧ ∀ (L : ℕ) (b : Boundary) {σ τ : Type*} [Fintype σ] [Fintype τ]
      (R : σ→Finset (Site L)) (A : Site L→Matrix τ σ ℂ) (C : ℝ), 0≤C →
    (∀ x (y : σ→ℂ), (∀i,R i≠∅ → y i=0) → (A x).mulVec y=0) →
    (∀ x (k : ℕ) (y : σ→ℂ), (∀i,¬Disjoint (R i) (spinLightConeBall b x k) → y i=0) →
      excitationVectorMass ((A x).mulVec y) ≤ (C/(1+(k:ℝ))^4)^2 * excitationVectorMass y) →
    ∀ y : σ→ℂ, ∑x,excitationVectorMass ((A x).mulVec y) ≤ (D*C)^2*excitationNumberMass R y := by
  classical
  let f (k : ℕ) := 3/(1+(k:ℝ))^3
  have hf : ∀k,0≤f k := by intro k; dsimp [f]; positivity
  let D := ∑' k,f k
  have hD : 0≤D := tsum_nonneg hf
  refine ⟨D,hD,?_⟩
  intro L b σ τ _ _ R A C hC hΩ hsmall y
  let V (k : ℕ) (x : Site L) (i : σ) := if Disjoint (R i) (spinLightConeBall b x k) then y i else 0
  let U (k : ℕ) := excitationStack A (V k)
  let E := excitationNumberMass R y
  have hE : 0≤E := Finset.sum_nonneg (fun _ _=>by positivity)
  have hu₀ : U 0=excitationStack A (fun _=>y) := by
    have hb (x : Site L) : spinLightConeBall b x 0=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro z hz
      exact (Nat.not_lt_zero _) ((mem_spinLightConeBall_iff_dist b x z 0).mp hz)
    simp only [U,V,hb,Finset.disjoint_empty_right,ite_true]
  obtain ⟨N,hN⟩ := pnUniformEnd (L:=L) b
  have htop : U N=0 := by
    have hnull (x : Site L) : (A x).mulVec (V N x)=0 := by
      apply hΩ; intro i hi
      have hn : ¬Disjoint (R i) Finset.univ := by
        obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hi
        exact Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_univ z⟩
      simp [V,hN x,hn]
    ext z; exact congrFun (hnull z.1) z.2
  have hlink (k : ℕ) : ‖U k-U (k+1)‖ ≤ C*f k*Real.sqrt E := by
    let m (x : Site L) (i : σ) := Disjoint (R i) (spinLightConeBall b x k) ∧ ¬Disjoint (R i) (spinLightConeBall b x (k+1))
    let T (x : Site L) (i : σ) := if m x i then y i else 0
    have hv (x : Site L) : V k x-V (k+1) x=T x := by
      funext i
      have hinc : Disjoint (R i) (spinLightConeBall b x (k+1)) → Disjoint (R i) (spinLightConeBall b x k) :=
        fun h=>h.mono_right (pnBallMono b x (Nat.le_succ k))
      by_cases h1 : Disjoint (R i) (spinLightConeBall b x k) <;> by_cases h2 : Disjoint (R i) (spinLightConeBall b x (k+1)) <;>
        simp_all [V,T,m]
    have heq : U k-U (k+1)=excitationStack A T := by
      ext z
      change (A z.1).mulVec (V k z.1) z.2-(A z.1).mulVec (V (k+1) z.1) z.2=(A z.1).mulVec (T z.1) z.2
      rw [←hv z.1,Matrix.mulVec_sub]; rfl
    have hT (x : Site L) := hsmall x k (T x) (fun i hi=>by simp [T,m,hi])
    have hm : ∑x,excitationVectorMass (T x)≤(2*((k+1:ℕ):ℝ)+1)^2*E :=
      excitation_shell_mass_le b (k+1) R y m (fun _ _ h=>h.2)
    let q : ℝ := C/(1+(k:ℝ))^4
    have hq : 0≤q := by dsimp [q]; positivity
    have hh : ‖excitationStack A T‖^2 ≤ q^2*((2*((k+1:ℕ):ℝ)+1)^2*E) := by
      rw [excitationStack_sq]
      apply (Finset.sum_le_sum (fun x _=> hT x)).trans
      change (∑x,q^2*excitationVectorMass (T x))≤_
      rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    have hg : q*(2*((k+1:ℕ):ℝ)+1)≤C*f k := by
      have hd : 0<(1+(k:ℝ)) := by positivity
      dsimp only [q,f]; push_cast
      calc
        _ ≤ C/(1+(k:ℝ))^4*(3*(1+(k:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [Nat.cast_nonneg (α:=ℝ) k]
        _ = _ := by field_simp
    rw [heq]
    apply ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC (hf _)) (Real.sqrt_nonneg _))).mp)
    calc
      _ ≤ _ := hh
      _ = (q*(2*((k+1:ℕ):ℝ)+1))^2*E := by ring
      _ ≤ (C*f k)^2*E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) hE
      _ = _ := by rw [mul_pow (C*f k),Real.sq_sqrt hE]
  have hbound (n : ℕ) : ‖U 0-U n‖≤(∑k∈Finset.range n,f k)*(C*Real.sqrt E) := by
    induction n with
    | zero=>simp
    | succ n ih=>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (U n) _).trans
      apply (add_le_add ih (hlink n)).trans_eq
      rw [Finset.sum_range_succ]; ring
  have hh := hbound N
  rw [htop,sub_zero,hu₀] at hh
  have hd := pnSummable.sum_le_tsum (Finset.range N) (fun k _=>hf k)
  have hend := hh.trans (mul_le_mul_of_nonneg_right hd (mul_nonneg hC (Real.sqrt_nonneg _)))
  rw [←excitationStack_sq A (fun _=>y)]
  calc
    _ ≤ (D*(C*Real.sqrt E))^2 := pow_le_pow_left₀ (norm_nonneg _) hend 2
    _ = _ := by change _=(D*C)^2*E; rw [←mul_assoc,mul_pow,Real.sq_sqrt hE]

end TFIMCKG
