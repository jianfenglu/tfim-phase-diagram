module
public import TFIMCKG.ProductNumberSummation

/-! Correct scale-sensitive version of Appendix A Lemma 6.1(1).
An initial large ball is followed by coarse shells. Thin shell summation
near zero unnecessarily squares the initial-radius loss in d=2. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {L : ℕ} {σ τ : Type*} [Fintype σ] [Fintype τ]

set_option maxHeartbeats 1000000 in
/-- The coefficient for the step j is exactly the next-ball volume square
root bound `2*r(j+1)+1` times the local-vacuum norm e(j). In particular
setting r(0)=0, r(j+1)=2^j*ℓ, e(0)=k gives O(ℓ*k), not O(ℓ²*k). -/
theorem exterior_coarse_number_shells
    (b : Boundary) (R : σ→Finset (Site L)) (A : Site L→Matrix τ σ ℂ)
    (r : ℕ→ℕ) (r0 : r 0=0) (hr : Monotone r)
    (hReach : ∃ N, ∀x : Site L,spinLightConeBall b x (r N)=Finset.univ)
    (e : ℕ→ℝ) (he : ∀j,0≤e j)
    (hSum : Summable (fun j=>(2*((r (j+1):ℕ):ℝ)+1)*e j))
    (hΩ : ∀ x (y : σ→ℂ), (∀i,R i≠∅ → y i=0) → (A x).mulVec y=0)
    (hsmall : ∀ x (k : ℕ) (y : σ→ℂ),
      (∀i,¬Disjoint (R i) (spinLightConeBall b x (r k)) → y i=0) →
      excitationVectorMass ((A x).mulVec y) ≤ (e k)^2*excitationVectorMass y) :
    ∀ y : σ→ℂ, ∑x,excitationVectorMass ((A x).mulVec y) ≤
      (∑'j,(2*((r (j+1):ℕ):ℝ)+1)*e j)^2*excitationNumberMass R y := by
  classical
  let f (k : ℕ) := (2*((r (k+1):ℕ):ℝ)+1)*e k
  have hf (k : ℕ) : 0≤f k := by unfold f; positivity [he k]
  intro y
  let V (k : ℕ) (x : Site L) (i : σ) :=
    if Disjoint (R i) (spinLightConeBall b x (r k)) then y i else 0
  let U (k : ℕ) := excitationStack A (V k)
  let E := excitationNumberMass R y
  have hE : 0≤E := Finset.sum_nonneg (fun _ _=>by positivity)
  have hu₀ : U 0=excitationStack A (fun _=>y) := by
    have hb (x : Site L) : spinLightConeBall b x (r 0)=∅ := by
      rw [r0]
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro z hz
      exact (Nat.not_lt_zero _) ((mem_spinLightConeBall_iff_dist b x z 0).mp hz)
    simp only [U,V,hb,Finset.disjoint_empty_right,ite_true]
  obtain ⟨N,hN⟩ := hReach
  have htop : U N=0 := by
    have hnull (x : Site L) : (A x).mulVec (V N x)=0 := by
      apply hΩ; intro i hi
      have hn : ¬Disjoint (R i) Finset.univ := by
        obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hi
        exact Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_univ z⟩
      simp [V,hN x,hn]
    ext z; exact congrFun (hnull z.1) z.2
  have hlink (k : ℕ) : ‖U k-U (k+1)‖ ≤ f k*Real.sqrt E := by
    let m (x : Site L) (i : σ) := Disjoint (R i) (spinLightConeBall b x (r k)) ∧
      ¬Disjoint (R i) (spinLightConeBall b x (r (k+1)))
    let T (x : Site L) (i : σ) := if m x i then y i else 0
    have hv (x : Site L) : V k x-V (k+1) x=T x := by
      funext i
      have hinc : Disjoint (R i) (spinLightConeBall b x (r (k+1))) →
          Disjoint (R i) (spinLightConeBall b x (r k)) := by
        intro h
        apply h.mono_right
        intro z hz
        exact (mem_spinLightConeBall_iff_dist b x z _).mpr
          (((mem_spinLightConeBall_iff_dist b x z _).mp hz).trans_le (hr (Nat.le_succ k)))
      by_cases h1 : Disjoint (R i) (spinLightConeBall b x (r k)) <;>
        by_cases h2 : Disjoint (R i) (spinLightConeBall b x (r (k+1))) <;> simp_all [V,T,m]
    have heq : U k-U (k+1)=excitationStack A T := by
      ext z
      change (A z.1).mulVec (V k z.1) z.2-(A z.1).mulVec (V (k+1) z.1) z.2=(A z.1).mulVec (T z.1) z.2
      rw [←hv z.1,Matrix.mulVec_sub]; rfl
    have hT (x : Site L) := hsmall x k (T x) (fun i hi=>by simp [T,m,hi])
    have hm : ∑x,excitationVectorMass (T x)≤(2*((r (k+1):ℕ):ℝ)+1)^2*E :=
      excitation_shell_mass_le b (r (k+1)) R y m (fun _ _ h=>h.2)
    have hh : ‖excitationStack A T‖^2 ≤ (e k)^2*((2*((r (k+1):ℕ):ℝ)+1)^2*E) := by
      rw [excitationStack_sq]
      apply (Finset.sum_le_sum (fun x _=>hT x)).trans
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    rw [heq]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hf k) (Real.sqrt_nonneg _))).mp
    calc
      _ ≤ _ := hh
      _ = _ := by rw [mul_pow,Real.sq_sqrt hE]; unfold f; ring
  have hbound (n : ℕ) : ‖U 0-U n‖≤(∑k∈Finset.range n,f k)*Real.sqrt E := by
    induction n with
    | zero=>simp
    | succ n ih=>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (U n) _).trans
      apply (add_le_add ih (hlink n)).trans_eq
      rw [Finset.sum_range_succ]; ring
  have hh := hbound N
  rw [htop,sub_zero,hu₀] at hh
  have hd := hSum.sum_le_tsum (Finset.range N) (fun k _=>hf k)
  have hend := hh.trans (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
  rw [←excitationStack_sq A (fun _=>y)]
  calc
    _ ≤ ((∑'k,f k)*Real.sqrt E)^2 := pow_le_pow_left₀ (norm_nonneg _) hend 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt hE]

end TFIMCKG
