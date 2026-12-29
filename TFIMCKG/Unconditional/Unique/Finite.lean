module

public import TFIMCKG.Unconditional.Unique.Observe
public import TFIMCKG.Unconditional.Unique.Defect

/-!
# Recovering a finite pair up to a uniform dyadic error

All constants depend on the chosen local rectangle and g. In particular
the error tends to zero independently of the ambient graph, the vertex
collapse, and the number of fine links in a coarse block.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical Fin.NatCast

variable {V W E F T : Type} {M n w : ℕ} {K g : ℝ}

private theorem abs_link (hM : M+1 = 2^n*w) (hK : 0 < K) (g : ℝ)
    (s d : E → V) (q : V → Fin (M+1) → Bool)
    (z : (E ⊕ V) × ℕ) (hz : valid n z) :
    |linkMean M n w K g s d q z| ≤ 1 := by
  rcases z with ⟨e|x,j⟩
  · exact abs_bridgeValue hM hz.1 hK g _ _
  · rw [linkMean, rodValue_eq hM hz.1]
    split <;> norm_num

private theorem good_link [Fintype V] {f : V → W} {a b : ℕ}
    {ω : GraphFKEdge W F M → Bool} (s d : E → V) (q : V → Fin (M+1) → Bool)
    (hc : ∀ x i, ω (.inr (f x, i)) = true → q x i = q x (i+1))
    (hM : M+1 = 2^n*w) (h : ¬ bad f n a b ω) (hK : 0 < K) (g : ℝ)
    (z : (E ⊕ V) × ℕ) (hz : valid n z) :
    linkMean M n w K g s d q z = sign s d (fun x j => q x ((j*w : ℕ) : Fin (M+1))) z := by
  rcases z with ⟨e|x,j⟩
  · have hj : j = 0 := hz.2 e rfl
    have h₀ (x : V) (i : Fin (M+1)) (hi : i ∈ band M n j) :=
      (constant_at q hc hM h x hz.1 (by simp [hj]) i hi).symm
    exact bridgeValue_eq hM hz.1 hK g _ _ _ _ (h₀ _) (h₀ _)
  · rw [linkMean, rodValue_eq hM hz.1, sign]
    have he := agrees_iff q hc hM h x (j := j) hz.1
    simp only [he]
    cases q x ((j*w : ℕ) : Fin (M+1)) <;> cases q x (((j+1)*w : ℕ) : Fin (M+1)) <;>
      norm_num [spin]

def error (N n : ℕ) (g : ℝ) : ℝ := 2 * (N * ((12*g + (4*g)^2) / (2:ℝ)^n))

theorem mesh_error [Fintype V] [Fintype W] [Fintype F] [Fintype T]
    (s d : E → V) (s' d' : F → W) (f : V ↪ W) (e : E ↪ F)
    (hi : ∀ i, (f (s i) = s' (e i) ∧ f (d i) = d' (e i)) ∨
      (f (s i) = d' (e i) ∧ f (d i) = s' (e i))) (π : GraphFKVertex W M → T)
    (hM : M+1 = 2^n*w) (hK : 0 < K) (hg : 0 < g) (x y : V)
    {t u : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) (hu : u ∈ Set.Ico (0:ℝ) 1)
    (S : Finset ((E ⊕ V) × ℕ)) (hS : ∀ z ∈ S, valid n z)
    (hpair : ∀ q : V → ℕ → Bool, (∏ z ∈ S, sign s d q z) =
      spin (q x (index n t)) * spin (q y (index n u))) :
    let J := graphFKCoupling (V := W) M (fun _ : F => K) g
    let src := π ∘ graphFKSrc s'
    let dst := π ∘ graphFKDst d'
    |fkFreeAverage src dst J (fun ω => if fkIntrinsicConnected src dst ω
        (π (f x, halfOpenCircleCell M t)) (π (f y, halfOpenCircleCell M u)) then 1 else 0) -
      fkFreeAverage src dst J (fun ω => estimate M n w K g S
        (fun z => orderedFKMeshDyadicCode M ω (coord f e n z.val)))| ≤
      error (Fintype.card V) n g := by
  intro J src dst
  let G (σ : T → Bool) := ∏ z ∈ S, linkMean M n w K g s d (fun x i => σ (π (f x, i))) z
  have hJ : ∀ i, 0 ≤ J i := graphFKCoupling_nonneg M _ g hg (fun _ => hK.le)
  have hb := bad_le src dst (fun _ => K) g (fun _ => hK.le) hg f hM
    (index_lt n t) (index_lt n u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  refine connection_approx src dst J hJ _ _ _ G _ (fun σ =>
    joint_estimate s d s' d' f e hi π hM K hg σ S) ?_ ?_
  · intro σ
    unfold G
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun z hz => abs_link hM hK g s d _ z (hS z hz))
  · intro ω σ hc h
    let q (x : V) (i : Fin (M+1)) := σ (π (f x, i))
    have hq : ∀ x i, ω (.inr (f x, i)) = true → q x i = q x (i+1) :=
      fun x i hi => hc (.inr (f x, i)) hi
    have he := Finset.prod_congr (s₁ := S) rfl
      (fun z hz => good_link s d q hq hM h hK g z (hS z hz))
    rw [hpair, constant_at q hq hM h x (index_lt n t) (by simp) _ (index_mem hM ht),
      constant_at q hq hM h y (index_lt n u) (by simp) _ (index_mem hM hu)] at he
    exact he

end TFIMCKG.Unique
