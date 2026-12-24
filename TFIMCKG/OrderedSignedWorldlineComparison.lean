module
public import TFIMCKG.DisorderedPinnedGridInfluence
public import TFIMCKG.OrderedGraphTrotter

/-! Finite worldline specification with the actual signed exterior
fields. The full test is increasing in all interior mesh spins; no
sign, time regularity, or magnitude condition beyond ±1 is placed on
the exterior mesh spin paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

section Comparison
variable {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]

theorem orderedIsingMean_order_of_monotone (s d : E→V) (J : E→ℝ) (h k : V→ℝ)
    (hJ : ∀ e,0≤J e) (hk : ∀ x,h x≤k x)
    (F : SpinConfig V→ℝ) (hF : ∀ a b,disorderedSpinOrdered a b→F a≤F b) :
    disorderedIsingMean s d J h F≤disorderedIsingMean s d J k F := by
  obtain ⟨p,hp,hL,hR⟩ := disorderedIsing_monotone_coupling s d J h k hJ hk
  unfold disorderedIsingMean
  rw [← hL,← hR,disorderedLawMean_marginal,disorderedLawMean_marginal]
  unfold disorderedLawMean
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left (hF c.1.1 c.1.2 c.2) (hp.1 c)

end Comparison

variable {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]

/-- Each collar label is one actual crossing spatial bond, so corners
with several incident outside neighbors have all their contributions. -/
def orderedSignedWorldlineMeshField (M : ℕ) (K : ℝ) (collar : H→V)
    (B : H→Fin (M+1)→Bool) (x : GraphFKVertex V M) : ℝ :=
  ∑ h, if collar h=x.1 then K/((M:ℝ)+1)*spin (B h x.2) else 0

theorem orderedSignedWorldlineMeshField_sandwich (M : ℕ) (K : ℝ) (hK : 0≤K)
    (collar : H→V) (B : H→Fin (M+1)→Bool) (x : GraphFKVertex V M) :
    orderedSignedWorldlineMeshField M K collar (fun _ _=>false) x≤
      orderedSignedWorldlineMeshField M K collar B x ∧
    orderedSignedWorldlineMeshField M K collar B x≤
      orderedSignedWorldlineMeshField M K collar (fun _ _=>true) x := by
  have hq : 0≤K/((M:ℝ)+1) := div_nonneg hK (by positivity)
  unfold orderedSignedWorldlineMeshField
  constructor <;> apply Finset.sum_le_sum <;> intro h _ <;> by_cases hh : collar h=x.1
  · simp only [if_pos hh]
    exact mul_le_mul_of_nonneg_left (by cases B h x.2 <;> norm_num [spin]) hq
  · simp [hh]
  · simp only [if_pos hh]
    exact mul_le_mul_of_nonneg_left (by cases B h x.2 <;> norm_num [spin]) hq
  · simp [hh]

def orderedSignedWorldlineMeshMean (M : ℕ) (s d : E→V) (collar : H→V) (K g : ℝ)
    (B : H→Fin (M+1)→Bool) (F : SpinConfig (GraphFKVertex V M)→ℝ) : ℝ :=
  disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>K) g)
    (orderedSignedWorldlineMeshField M K collar B) F

theorem orderedSignedWorldlineMeshMean_sandwich (M : ℕ) (s d : E→V) (collar : H→V)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (B : H→Fin (M+1)→Bool)
    (F : SpinConfig (GraphFKVertex V M)→ℝ) (hF : ∀ a b,disorderedSpinOrdered a b→F a≤F b) :
    orderedSignedWorldlineMeshMean M s d collar K g (fun _ _=>false) F≤
      orderedSignedWorldlineMeshMean M s d collar K g B F ∧
    orderedSignedWorldlineMeshMean M s d collar K g B F≤
      orderedSignedWorldlineMeshMean M s d collar K g (fun _ _=>true) F := by
  unfold orderedSignedWorldlineMeshMean
  have hJ := graphFKCoupling_nonneg (V := V) M (fun _ : E=>K) g hg (fun _=>hK)
  have hS := orderedSignedWorldlineMeshField_sandwich M K hK collar B
  exact ⟨orderedIsingMean_order_of_monotone _ _ _ _ _ hJ (fun x=>(hS x).1) F hF,
    orderedIsingMean_order_of_monotone _ _ _ _ _ hJ (fun x=>(hS x).2) F hF⟩

private theorem orderedWorldline_spin_order {A : Type*} {a b : SpinConfig A}
    (h : disorderedSpinOrdered a b) (x : A) : spin (a x)≤spin (b x) := by
  have hx := h x
  cases ha : a x <;> cases hb : b x <;> simp_all [spin]

theorem orderedSignedWorldlineMeshMean_spin_sandwich (M : ℕ) (s d : E→V) (collar : H→V)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (B : H→Fin (M+1)→Bool) (x : V) :
    let F := fun a : SpinConfig (GraphFKVertex V M) => spin (a (x,0))
    orderedSignedWorldlineMeshMean M s d collar K g (fun _ _=>false) F≤
      orderedSignedWorldlineMeshMean M s d collar K g B F ∧
    orderedSignedWorldlineMeshMean M s d collar K g B F≤
      orderedSignedWorldlineMeshMean M s d collar K g (fun _ _=>true) F :=
  orderedSignedWorldlineMeshMean_sandwich M s d collar K g hK hg B _
    (fun a b h=>orderedWorldline_spin_order h (x,0))

def orderedWorldlineMeshSparseTilt (M : ℕ) (k : ℕ) (pos : Fin k→V) (t : ℝ)
    (a : SpinConfig (GraphFKVertex V M)) : ℝ :=
  Real.exp (t/(M+1:ℝ) * ∑ i,∑ j : Fin (M+1),spin (a (pos i,j)))

theorem orderedWorldlineMeshSparseTilt_monotone (M k : ℕ) (pos : Fin k→V)
    (t : ℝ) (ht : 0≤t) (a b : SpinConfig (GraphFKVertex V M))
    (hab : disorderedSpinOrdered a b) :
    orderedWorldlineMeshSparseTilt M k pos t a≤orderedWorldlineMeshSparseTilt M k pos t b := by
  unfold orderedWorldlineMeshSparseTilt
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ht (by positivity))
  exact Finset.sum_le_sum (fun _ _=>Finset.sum_le_sum (fun _ _=>orderedWorldline_spin_order hab _))

end TFIMCKG
