module

public import TFIMCKG.OrderedPinDerivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Finite ferromagnetic correlation positivity and the comparison of
matching and opposite pins used in the ordered column argument. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section
variable {V E : Type*} [Fintype V] [Fintype E]

private def siteMonomial (d : V → ℕ) (s : V → Bool) : ℝ :=
  ∏ x, spin (s x) ^ d x

private theorem siteMonomial_inc (d : V → ℕ) (s : V → Bool) (x : V) :
    siteMonomial (fun y => d y + if y=x then 1 else 0) s = siteMonomial d s * spin (s x) := by
  classical
  unfold siteMonomial
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  simp

private theorem fk_exp_edge_decompose (J : ℝ) (a b : Bool) :
    Real.exp (J * spin a * spin b) = Real.cosh J + Real.sinh J * spin a * spin b := by
  cases a <;> cases b <;>
    simp [spin, ← Real.cosh_add_sinh]

/-- GKS positivity of *all* spin monomials, with arbitrary nonnegative
ferromagnetic couplings and arbitrary site factors favoring plus (including
hard plus pins). The proof expands edges one at a time. -/
theorem fkFerromagnetic_monomial_nonneg (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (w : V → Bool → ℝ) (w₀ : ∀ x, 0 ≤ w x false)
    (wpos : ∀ x, w x false ≤ w x true) (d : V → ℕ) :
    0 ≤ ∑ s : V → Bool, (∏ x, spin (s x)^d x) * (∏ x, w x (s x)) *
      fkSpinWeight src dst J s := by
  classical
  let W := fun s : V → Bool => ∏ x, w x (s x)
  let eWeight := fun (e : E) (s : V → Bool) => Real.exp (J e * spin (s (src e)) * spin (s (dst e)))
  suffices h : ∀ B : Finset E, ∀ ν : V → ℕ,
      0 ≤ ∑ s : V → Bool, siteMonomial ν s * W s * ∏ e ∈ B, eWeight e s by
    exact h Finset.univ d
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro ν
    simp only [Finset.prod_empty, mul_one]
    let q := fun (x : V) (b : Bool) => spin b ^ ν x * w x b
    have hf : (∑ s : V → Bool, siteMonomial ν s * W s) =
        ∏ x : V, ∑ b : Bool, q x b := by
      simp only [siteMonomial, W, ← Finset.prod_mul_distrib]
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) q)
    rw [hf]
    apply Finset.prod_nonneg
    intro x _
    rcases neg_one_pow_eq_or ℝ (ν x) with h | h <;>
      simp [q, spin, h] <;> linarith [w₀ x, wpos x]
  | @insert e B he ih =>
    intro ν
    let ν' := fun x => ν x + if x=src e then 1 else 0
    let ν'' := fun x => ν' x + if x=dst e then 1 else 0
    have hm (s : V → Bool) : siteMonomial ν'' s =
        siteMonomial ν s * spin (s (src e)) * spin (s (dst e)) := by
      rw [show siteMonomial ν'' s = _ from siteMonomial_inc ν' s (dst e)]
      rw [show siteMonomial ν' s = _ from siteMonomial_inc ν s (src e)]
    have hx (s : V → Bool) :
        siteMonomial ν s * W s * ∏ f ∈ insert e B, eWeight f s =
        Real.cosh (J e) * (siteMonomial ν s * W s * ∏ f ∈ B, eWeight f s) +
        Real.sinh (J e) * (siteMonomial ν'' s * W s * ∏ f ∈ B, eWeight f s) := by
      rw [Finset.prod_insert he, hm]
      dsimp only [eWeight]
      rw [fk_exp_edge_decompose (J e)]
      ring
    simp_rw [hx]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih ν))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (ih ν''))

/-- All-plus pinned two-point *unnormalized* correlation is nonnegative.
Hard pins are local 0/1 weights, not a limit in an external field. -/
theorem fkPlusPin_twoPointSum_nonneg (src dst : E → V) (lo hi : Finset V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (i j : V) :
    0 ≤ ∑ s : V → Bool, if fkPins lo hi true s then
      spin (s i) * spin (s j) * fkSpinWeight src dst J s else 0 := by
  classical
  let w := fun (x : V) (b : Bool) => if (x ∈ lo ∨ x ∈ hi) ∧ b = false then (0 : ℝ) else 1
  let d₁ := fun x : V => (0 : ℕ) + if x=i then 1 else 0
  let d := fun x : V => d₁ x + if x=j then 1 else 0
  have hm (s : V → Bool) : siteMonomial d s = spin (s i) * spin (s j) := by
    rw [show siteMonomial d s = _ from siteMonomial_inc d₁ s j,
      show siteMonomial d₁ s = _ from siteMonomial_inc (fun _ => 0) s i]
    simp [siteMonomial]
  have hw (s : V → Bool) : (∏ x, w x (s x)) = if fkPins lo hi true s then 1 else 0 := by
    split_ifs with hs
    · apply Finset.prod_eq_one
      intro x _
      have hsc : x ∈ lo ∨ x ∈ hi → s x = true := fun hx => hx.elim (hs.1 x) (hs.2 x)
      by_cases hx : x ∈ lo ∨ x ∈ hi
      · simp [w,hx,hsc hx]
      · simp [w,hx]
    · have hex : ∃ x, (x ∈ lo ∨ x ∈ hi) ∧ s x = false := by
        by_contra! hn
        apply hs
        exact ⟨fun x hx => by simpa using hn x (Or.inl hx),
          fun x hx => by simpa using hn x (Or.inr hx)⟩
      obtain ⟨x,hx,hf⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      simp [w,hx,hf]
  have h := fkFerromagnetic_monomial_nonneg src dst J hJ w
    (fun _ => by dsimp [w]; split <;> norm_num)
    (fun x => by by_cases h : x ∈ lo ∨ x ∈ hi <;> simp [w,h]) d
  change 0 ≤ ∑ s : V → Bool, siteMonomial d s * (∏ x, w x (s x)) * fkSpinWeight src dst J s at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro s _
  rw [hm,hw]
  split_ifs <;> simp

private def replicaPartner (a s : V → Bool) (x : V) : Bool :=
  if a x then s x else !(s x)

private def pinReplicaEquiv (V : Type*) : ((V → Bool) × (V → Bool)) ≃
    ((V → Bool) × (V → Bool)) where
  toFun p := (fun x => decide (p.1 x = p.2 x), p.1)
  invFun p := (p.2, replicaPartner p.1 p.2)
  left_inv := by
    rintro ⟨s,t⟩
    change (s, replicaPartner (fun x => decide (s x = t x)) s) = (s,t)
    apply congrArg (fun v => (s,v))
    funext x
    cases h : s x <;> cases k : t x <;> simp [replicaPartner, h,k]
  right_inv := by
    rintro ⟨a,s⟩
    change ((fun x => decide (s x = replicaPartner a s x)),s) = (a,s)
    apply congrArg (fun v => (v,s))
    funext x
    cases h : a x <;> cases k : s x <;> simp [replicaPartner, h,k]

omit [Fintype V] in
private theorem fkReplicaPins_iff (lo hi : Finset V) (a s : V → Bool) (hs : fkPins lo hi true s) :
    fkPins lo hi false (replicaPartner a s) ↔ fkPins lo hi false a := by
  constructor <;> rintro ⟨p,q⟩ <;> constructor
  · intro x hx
    simpa [replicaPartner, hs.1 x hx] using p x hx
  · intro x hx
    simpa [replicaPartner, hs.2 x hx] using q x hx
  · intro x hx
    simp [replicaPartner, hs.1 x hx, p x hx]
  · intro x hx
    simp [replicaPartner, hs.2 x hx, q x hx]

omit [Fintype V] in
/-- At fixed agreement pattern the two replica weights collapse to a
ferromagnet on same-class edges. -/
private theorem fkSpinWeight_mul_partner (src dst : E → V) (J : E → ℝ) (a s : V → Bool) :
    fkSpinWeight src dst J s * fkSpinWeight src dst J (replicaPartner a s) =
      fkSpinWeight src dst (fun e => if a (src e) = a (dst e) then 2*J e else 0) s := by
  classical
  unfold fkSpinWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Real.exp_add]
  congr 1
  cases h : a (src e) <;> cases k : a (dst e) <;> simp [replicaPartner, h,k, spin_not] <;> ring

omit [Fintype V] in
private theorem replicaPolarization (i j : V) (a s : V → Bool) :
    (spin (s i) + spin (replicaPartner a s i)) * (spin (s j) - spin (replicaPartner a s j)) =
      if a i = true ∧ a j = false then 4 * (spin (s i)*spin (s j)) else 0 := by
  cases h : a i <;> cases k : a j <;> simp [replicaPartner, h,k]; ring

/-- Pinned weights as densities with respect to counting measure. -/
def fkPinDensity (src dst : E → V) (lo hi : Finset V) (J : E → ℝ)
    (v : Bool) (s : V → Bool) : ℝ := if fkPins lo hi v s then fkSpinWeight src dst J s else 0

/-- The unnormalized two-replica polarization is nonnegative, even when
the second ensemble has opposite pins. Conditional on the agreement
pattern the remaining correlation is an ordinary all-plus two-point GKS
correlation on the subgraph of equal replica classes. -/
theorem fkPinReplica_polarization_nonneg (src dst : E → V) (lo hi : Finset V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (i j : V) :
    0 ≤ ∑ s : V → Bool, ∑ t : V → Bool,
      ((spin (s i) + spin (t i)) * (spin (s j) - spin (t j))) *
      (fkPinDensity src dst lo hi J true s * fkPinDensity src dst lo hi J false t) := by
  classical
  let W := fkPinDensity src dst lo hi J
  let f := fun s t : V → Bool => ((spin (s i) + spin (t i)) * (spin (s j) - spin (t j))) *
    (W true s * W false t)
  let J' := fun (a : V → Bool) (e : E) => if a (src e) = a (dst e) then 2*J e else 0
  have hJ' (a : V → Bool) (e : E) : 0 ≤ J' a e := by
    dsimp [J']; split <;> linarith [hJ e]
  have hf (a s : V → Bool) :
      f s (replicaPartner a s) =
      if fkPins lo hi false a ∧ a i = true ∧ a j = false then
        4*(if fkPins lo hi true s then spin (s i)*spin (s j)*fkSpinWeight src dst (J' a) s else 0)
      else 0 := by
    dsimp only [f,W,fkPinDensity]
    rw [replicaPolarization]
    by_cases hs : fkPins lo hi true s
    · rw [ite_eq_left hs, fkReplicaPins_iff lo hi a s hs]
      by_cases hp : fkPins lo hi false a <;> by_cases hq : a i = true ∧ a j = false <;>
        simp [hp,hq,hs,fkSpinWeight_mul_partner,J']; ring
    · simp [hs]
  change 0 ≤ ∑ s, ∑ t, f s t
  have hswap : (∑ s, ∑ t, f s t) = ∑ a : V → Bool, ∑ s : V → Bool, f s (replicaPartner a s) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (pinReplicaEquiv V).symm _ _ (fun _ => rfl)
  rw [hswap]
  apply Finset.sum_nonneg
  intro a _
  simp_rw [hf]
  by_cases ha : fkPins lo hi false a ∧ a i = true ∧ a j = false
  · simp only [ite_eq_left ha, ← Finset.mul_sum]
    exact mul_nonneg (by norm_num) (fkPlusPin_twoPointSum_nonneg src dst lo hi (J' a) (hJ' a) i j)
  · simp [ha]

private theorem sum_replica_polarization {S : Type*} [Fintype S] (p q X Y : S → ℝ) :
    (∑ s, ∑ t, ((X s + X t)*(Y s - Y t))*(p s*q t)) =
      (∑ s, X s*Y s*p s)*(∑ t, q t) - (∑ s, p s)*(∑ t, X t*Y t*q t) -
      ((∑ s, X s*p s)*(∑ t, Y t*q t) - (∑ s, Y s*p s)*(∑ t, X t*q t)) := by
  have hf (a b : S → ℝ) : (∑ s, a s)*(∑ t, b t) = ∑ s, ∑ t, a s*b t := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp only [hf, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem fkPinnedExpectation_eq_density (src dst : E → V) (lo hi : Finset V) (J : E → ℝ)
    (v : Bool) (F : (V → Bool) → ℝ) :
    fkPinnedExpectation src dst lo hi J v F =
      (∑ s, F s * fkPinDensity src dst lo hi J v s) /
      (∑ s, fkPinDensity src dst lo hi J v s) := by
  classical
  unfold fkPinnedExpectation fkPinDensity fkPinnedSpinPartition
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- Signed form of the finite pinning comparison, retaining both crossed
one-point expectations. -/
theorem fkPinned_crossMeans_le_corrDiff (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (i j : V) :
    let mean := fkPinnedExpectation src dst lo hi J
    let X := fun s : V → Bool => spin (s i)
    let Y := fun s : V → Bool => spin (s j)
    mean true X * mean false Y - mean true Y * mean false X ≤
      mean true (fun s => X s * Y s) - mean false (fun s => X s * Y s) := by
  classical
  let p := fkPinDensity src dst lo hi J true
  let q := fkPinDensity src dst lo hi J false
  let X := fun s : V → Bool => spin (s i)
  let Y := fun s : V → Bool => spin (s j)
  have h := fkPinReplica_polarization_nonneg src dst lo hi J hJ i j
  change 0 ≤ ∑ s, ∑ t, ((X s + X t)*(Y s - Y t)) * (p s*q t) at h
  rw [sum_replica_polarization] at h
  have zP : 0 < ∑ s, p s := fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd J true
  have zQ : 0 < ∑ s, q s := fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd J false
  dsimp only
  simp only [fkPinnedExpectation_eq_density]
  change (∑ s, X s*p s)/(∑ s, p s) * ((∑ t, Y t*q t)/(∑ t, q t)) -
    (∑ s, Y s*p s)/(∑ s, p s) * ((∑ t, X t*q t)/(∑ t, q t)) ≤
    (∑ s, X s*Y s*p s)/(∑ s, p s) - (∑ t, X t*Y t*q t)/(∑ t, q t)
  field_simp
  linarith

/-- Finite-volume Ginibre column bond inequality used by the manuscript,
proved for the *actual* matching and mixed pin ensembles on an arbitrary
finite ferromagnetic multigraph. No correlation inequality is assumed. -/
theorem fkPinned_ginibre_bond (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (i j : V) :
    let mean := fkPinnedExpectation src dst lo hi J
    let X := fun s : V → Bool => spin (s i)
    let Y := fun s : V → Bool => spin (s j)
    |mean true X * mean false Y - mean true Y * mean false X| ≤
      mean true (fun s => X s * Y s) - mean false (fun s => X s * Y s) := by
  dsimp only
  apply abs_le.mpr
  constructor
  · have h := fkPinned_crossMeans_le_corrDiff src dst lo hi hd J hJ j i
    dsimp only at h
    have heq : (fun s : V → Bool => spin (s j)*spin (s i)) =
        fun s => spin (s i)*spin (s j) := funext fun s => mul_comm _ _
    rw [heq] at h
    linarith
  · exact fkPinned_crossMeans_le_corrDiff src dst lo hi hd J hJ i j

/-- A pinned observable which is constant on all admissible spins has that
constant as its normalized expectation. -/
theorem fkPinnedExpectation_eq_const_of_pins (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E → ℝ) (v : Bool) (F : (V → Bool) → ℝ) (c : ℝ)
    (h : ∀ s, fkPins lo hi v s → F s = c) :
    fkPinnedExpectation src dst lo hi J v F = c := by
  classical
  unfold fkPinnedExpectation
  apply (div_eq_iff (fkPinnedSpinPartition_pos_of_disjoint src dst lo hi hd J v).ne').mpr
  unfold fkPinnedSpinPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : fkPins lo hi v s <;> simp [hs,h]

/-- On a column from an oppositely pinned bottom to the plus-pinned top,
the total comparison of neighboring correlations pays twice the square of
any positive lower bound on the matching-pin magnetizations. Adjacency is
not required for the algebra; in the application consecutive sites are
adjacent spatial bonds of the Trotter slice. -/
theorem fkPinned_ginibre_column (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (x : ℕ → V) (n : ℕ)
    (hlo : x 0 ∈ lo) (hhi : x n ∈ hi) (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ≤ n, m ≤ fkPinnedExpectation src dst lo hi J true
      (fun s => spin (s (x k)))) :
    2*m^2 ≤ ∑ k ∈ Finset.range n,
      (fkPinnedExpectation src dst lo hi J true (fun s => spin (s (x k))*spin (s (x (k+1)))) -
       fkPinnedExpectation src dst lo hi J false (fun s => spin (s (x k))*spin (s (x (k+1))))) := by
  let E := fkPinnedExpectation src dst lo hi J
  let M := fun (v : Bool) (k : ℕ) => E v (fun s => spin (s (x k)))
  let R := fun k => M false k / M true k
  have p₀ (v : Bool) : M v 0 = spin v :=
    fkPinnedExpectation_eq_const_of_pins src dst lo hi hd J v _ _ (fun s h => by rw [h.1 _ hlo])
  have pₙ (v : Bool) : M v n = 1 :=
    fkPinnedExpectation_eq_const_of_pins src dst lo hi hd J v _ _ (fun s h => by simp [h.2 _ hhi, spin])
  have hR₀ : R 0 = -1 := by simp [R,p₀,spin]
  have hRₙ : R n = 1 := by simp [R,pₙ]
  have var : 2 ≤ ∑ k ∈ Finset.range n, |R k - R (k+1)| := by
    have hv := dist_le_range_sum_dist R n
    rw [hR₀,hRₙ] at hv
    norm_num [Real.dist_eq] at hv
    exact hv
  calc
    _ ≤ m^2 * ∑ k ∈ Finset.range n, |R k - R (k+1)| := by
      nlinarith [mul_le_mul_of_nonneg_left var (sq_nonneg m)]
    _ = ∑ k ∈ Finset.range n, m^2 * |R k - R (k+1)| := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have a₀ : m ≤ M true k := hmag k (by omega)
      have a₁ : m ≤ M true (k+1) := hmag _ hk'
      have e : M true k * M true (k+1) * (R k - R (k+1)) =
          M true (k+1)*M false k - M true k*M false (k+1) := by
        dsimp only [R]
        field_simp [(hm.trans_le a₀).ne', (hm.trans_le a₁).ne']
      calc
        _ ≤ (M true k * M true (k+1)) * |R k - R (k+1)| := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul a₀ a₁ hm.le (hm.trans_le a₀).le) (abs_nonneg _)
        _ = |M true (k+1)*M false k - M true k*M false (k+1)| := by
          rw [← e, abs_mul, abs_of_nonneg (mul_nonneg (hm.trans_le a₀).le (hm.trans_le a₁).le)]
        _ = |M true k*M false (k+1) - M true (k+1)*M false k| := abs_sub_comm ..
        _ ≤ _ := fkPinned_ginibre_bond src dst lo hi hd J hJ (x k) (x (k+1))

end
end TFIMCKG
