module
public import TFIMCKG.SpinDoubledAlgebra
public import TFIMCKG.SpinCellPartition
public import TFIMCKG.TFIMSiteSum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # The physical positive-contraction cell layers of the Gaussian CKG parent

For the explicit ragged lattice partition, normalized full and cut cell sums
are positive contractions, terms on disjoint padded supports commute, and
the norm loss upon replacing the entire ordered sweep by its approximation
is linear in the number of cells, not in the Hilbert-space dimension.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
variable {L r : ℕ}
abbrev TFIMCellHilbert (L : ℕ) := EuclideanSpace ℂ (DoubledSpin (Site L))
abbrev TFIMCellOp (L : ℕ) := TFIMCellHilbert L →L[ℂ] TFIMCellHilbert L

def physicalCellSum (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r)
    (f : Site L → TFIMCellOp L) : TFIMCellOp L := ∑ x ∈ spinCellCore hr hrL u, f x

def physicalCellUpdate (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r)
    (k : ℝ) (f : Site L → TFIMCellOp L) : TFIMCellOp L := 1 - (k : ℂ) • physicalCellSum hr hrL u f

theorem sum_physicalCellSum (hr : 0 < r) (hrL : r ≤ L) (b : Boundary) (K g : ℝ) :
    (∑ u : SpinCellLabel L r, physicalCellSum hr hrL u (tfimSiteParent L b K g)) =
      (-gaussianVectorGenerator (hamiltonian_isHermitian L b K g) (pauliProposals L)).toContinuousLinearMap := by
  rw [← sum_tfimSiteParent]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (spinCellLabel hr hrL x)) _

theorem physicalCutCellUpdate_commute (hr : 0 < r) (hrL : r ≤ L) (b : Boundary) (K g k : ℝ)
    {u v : SpinCellLabel L r} (hd : Disjoint (spinCellPadded b hr hrL u) (spinCellPadded b hr hrL v)) :
    Commute (physicalCellUpdate hr hrL u k (fun x => tfimSiteCutParent L b K g x r))
      (physicalCellUpdate hr hrL v k (fun x => tfimSiteCutParent L b K g x r)) := by
  apply (Commute.one_left _).sub_left; apply (Commute.one_right _).sub_right
  apply Commute.smul_left; apply Commute.smul_right
  apply Commute.sum_left; intro x hx
  apply Commute.sum_right; intro y hy
  apply tfimSiteCutParent_commute_of_disjoint _ _ _ _ _ _ _ _ _ hr hr
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hu : z ∈ spinCellPadded b hr hrL u := Finset.mem_biUnion.mpr ⟨x,hx,hz⟩
  exact Finset.disjoint_left.mp hd hu (Finset.mem_biUnion.mpr ⟨y,hy,hz'⟩)

private theorem full_cut_positive (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) (r : ℕ) :
    0 ≤ tfimSiteParent L b K g i ∧ 0 ≤ tfimSiteCutParent L b K g i r := by
  let p (a : Fin 3) := pauliProposals L (i,a)
  have hp (a) := pauliProposals_isHermitian L (i,a)
  have hA {Q : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian) :
      0 ≤ (-gaussianVectorGenerator hQ p).toContinuousLinearMap := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    constructor
    · intro v w
      change inner ℂ (-(gaussianVectorGenerator hQ p v)) w = inner ℂ v (-(gaussianVectorGenerator hQ p w))
      rw [inner_neg_left, inner_neg_right,gaussianVectorGenerator_isSymmetric hQ p hp]
    · intro v
      change 0 ≤ (inner ℂ (-(gaussianVectorGenerator hQ p v)) v).re
      rw [show (inner ℂ (-(gaussianVectorGenerator hQ p v)) v).re = (inner ℂ v (-(gaussianVectorGenerator hQ p v))).re from inner_re_symm (𝕜 := ℂ) _ _]
      exact (gaussianParentOperator_norm_and_pos hQ p hp (norm_pauliProposals_spectral_le L i)).2 v
  exact ⟨hA _,hA _⟩

theorem physicalCellUpdate_pos_contraction (hr : 0<r) (hrL : r≤L) (u : SpinCellLabel L r)
    {B : ℝ} (hB : 0<B) (f : Site L → TFIMCellOp L) (hp : ∀ x, 0 ≤ f x) (hf : ∀ x, ‖f x‖ ≤ B) :
    let q := physicalCellUpdate hr hrL u (B * (((2*r)^2 : ℕ) : ℝ))⁻¹ f
    0 ≤ q ∧ ‖q‖ ≤ 1 := by
  let s := spinCellCore hr hrL u
  let M : ℝ := (((2*r)^2 : ℕ) : ℝ)
  have hm : 0<M := by dsimp [M]; positivity
  let k := (B*M)⁻¹
  have hk : 0<k := inv_pos.mpr (mul_pos hB hm)
  have hs : (s.card : ℝ) ≤ M := by dsimp [s,M]; exact_mod_cast spinCellCore_card_upper hr hrL u
  let H := (k : ℂ) • physicalCellSum hr hrL u f
  have hpos : 0 ≤ H := by
    dsimp [H]
    exact smul_nonneg (by exact_mod_cast hk.le) (Finset.sum_nonneg fun x _ => hp x)
  have hn : ‖H‖ ≤ 1 := by
    rw [show H=(k : ℂ) • physicalCellSum hr hrL u f from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    calc
      k * ‖physicalCellSum hr hrL u f‖ ≤ k * (∑ x ∈ s, ‖f x‖) := mul_le_mul_of_nonneg_left (norm_sum_le ..) hk.le
      _ ≤ k * (∑ _ ∈ s, B) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hf x) hk.le
      _ = k * (s.card * B) := by simp
      _ ≤ k * (M*B) := by gcongr
      _ = 1 := by dsimp [k]; rw [mul_comm M B,inv_mul_cancel₀ (ne_of_gt (mul_pos hB hm))]
  have hle := (CStarAlgebra.norm_le_one_iff_of_nonneg H hpos).mp hn
  have hq : 0 ≤ 1 - H := sub_nonneg.mpr hle
  exact ⟨hq,(CStarAlgebra.norm_le_one_iff_of_nonneg (1-H) hq).mpr (sub_le_self _ hpos)⟩

theorem norm_physicalCellUpdate_sub (hr : 0<r) (hrL : r≤L) (u : SpinCellLabel L r)
    {B : ℝ} (hB : 0<B) (f g : Site L → TFIMCellOp L) (e : ℝ) (he : 0≤e)
    (hfg : ∀ x, ‖f x-g x‖ ≤ e) :
    let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
    ‖physicalCellUpdate hr hrL u k f - physicalCellUpdate hr hrL u k g‖ ≤ e / B := by
  let s := spinCellCore hr hrL u
  let M : ℝ := (((2*r)^2 : ℕ) : ℝ)
  have hm : 0<M := by dsimp [M]; positivity
  let k := (B*M)⁻¹
  have hk : 0<k := inv_pos.mpr (mul_pos hB hm)
  have hs : (s.card : ℝ) ≤ M := by dsimp [s,M]; exact_mod_cast spinCellCore_card_upper hr hrL u
  change ‖(1 - (k : ℂ) • (∑ x ∈ s, f x)) - (1 - (k : ℂ) • (∑ x ∈ s, g x))‖ ≤ e/B
  rw [sub_sub_sub_cancel_left,← smul_sub (k : ℂ) (∑ x ∈ s, g x) (∑ x ∈ s, f x),← Finset.sum_sub_distrib,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  calc
    _ ≤ k * (∑ x ∈ s, ‖g x-f x‖) := mul_le_mul_of_nonneg_left (norm_sum_le ..) hk.le
    _ ≤ k * (∑ _ ∈ s, e) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => by rw [norm_sub_rev]; exact hfg x) hk.le
    _ = k * (s.card * e) := by simp
    _ ≤ k * (M*e) := by gcongr
    _ = e/B := by dsimp [k]; field_simp

theorem physicalFullCellUpdate_gibbsVector (hr : 0<r) (hrL : r≤L) (u : SpinCellLabel L r)
    (b : Boundary) (K g k : ℝ) :
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))
    physicalCellUpdate hr hrL u k (tfimSiteParent L b K g) Ω = Ω := by
  simp [physicalCellUpdate,physicalCellSum,tfimSiteParent_gibbsVector_zero]

/-- Each term of a possibly noncommutative ordered product may be replaced at
unit Lipschitz cost, as long as both sequences consist of contractions. -/
theorem norm_orderedSweep_replace {A : Type*} [NormedRing A] [NormOneClass A] {ι : Type*}
    (q s : ι → A) (l : List ι) (h1 : ∀ i, ‖q i‖ ≤ 1) (h2 : ∀ i, ‖s i‖ ≤ 1)
    (e : ℝ) (he : ∀ i, ‖q i-s i‖ ≤ e) :
    ‖(l.map q).prod‖ ≤ 1 ∧ ‖(l.map s).prod‖ ≤ 1 ∧
    ‖(l.map q).prod - (l.map s).prod‖ ≤ (l.length : ℝ)*e := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add_one]
    obtain ⟨h,h',err⟩ := ih
    refine ⟨(norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (h1 i) (norm_nonneg _)).trans (by simpa using h)),
      (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)).trans (by simpa using h')),?_⟩
    let Q := (l.map q).prod
    let S := (l.map s).prod
    have eqn : q i*Q - s i*S = q i*(Q-S)+(q i-s i)*S := by noncomm_ring
    rw [eqn]
    calc
      _ ≤ ‖q i*(Q-S)‖ + ‖(q i-s i)*S‖ := norm_add_le .. 
      _ ≤ ‖q i‖*‖Q-S‖ + ‖q i-s i‖*‖S‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ 1*‖Q-S‖ + ‖q i-s i‖*1 := by gcongr; exact h1 i
      _ ≤ _ := by dsimp [Q,S] at *; linarith [he i]

/-- Equation (12), in the original doubled Hilbert space: full and cut
physical cell gates are positive contractions for one universal normalization,
and both the sweep and its positive square are exponentially close. The
estimate holds for every ordering (even words with repeated cells). -/
theorem tfim_physical_cell_sweep (K g : ℝ) :
    ∃ B C a : ℝ, 0<B ∧ 0≤C ∧ 0<a ∧
      ∀ {L r : ℕ} (hr : 0<r) (hrL : r≤L) (b : Boundary) (l : List (SpinCellLabel L r)),
      let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
      let q := fun u => physicalCellUpdate hr hrL u k (tfimSiteParent L b K g)
      let s := fun u => physicalCellUpdate hr hrL u k (fun x => tfimSiteCutParent L b K g x r)
      let T := (l.map q).prod
      let U := (l.map s).prod
      let η := C * Real.exp (-a*(r:ℝ))
      (∀ u, 0 ≤ q u ∧ ‖q u‖ ≤ 1 ∧ 0 ≤ s u ∧ ‖s u‖ ≤ 1 ∧ ‖q u-s u‖ ≤ η) ∧
        ‖T-U‖ ≤ (l.length:ℝ)*η ∧ ‖star T*T - star U*U‖ ≤ 2*(l.length:ℝ)*η := by
  obtain ⟨D,hD,hd⟩ := tfimSiteParent_uniform_size_cut_pos
  obtain ⟨C,hA,hC,ha,h⟩ := tfimSiteParent_cut_norm_exp K g
  let B := D+1
  have hB : 0<B := by dsimp [B]; linarith
  refine ⟨B,C/B,hA,hB,div_nonneg hC hB.le,ha,?_⟩
  intro L r hr hrL b l
  let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hrL u k (tfimSiteParent L b K g)
  let s := fun u => physicalCellUpdate hr hrL u k (fun x => tfimSiteCutParent L b K g x r)
  let η := C/B*Real.exp (-hA*(r:ℝ))
  have hb (i : Site L) : ‖tfimSiteParent L b K g i‖ ≤ B ∧ ‖tfimSiteCutParent L b K g i r‖ ≤ B := by
    have hs := (hd L b K g i r).1
    dsimp [B]; constructor <;> linarith [norm_nonneg (tfimSiteParent L b K g i),norm_nonneg (tfimSiteCutParent L b K g i r)]
  have hq (u) : 0 ≤ q u ∧ ‖q u‖ ≤ 1 := physicalCellUpdate_pos_contraction hr hrL u hB _
    (fun x => (full_cut_positive L b K g x r).1) (fun x => (hb x).1)
  have hs (u) : 0 ≤ s u ∧ ‖s u‖ ≤ 1 := physicalCellUpdate_pos_contraction hr hrL u hB _
    (fun x => (full_cut_positive L b K g x r).2) (fun x => (hb x).2)
  have he (u) : ‖q u-s u‖ ≤ η := by
    apply (norm_physicalCellUpdate_sub hr hrL u hB _ _ _ (mul_nonneg hC (Real.exp_pos _).le)
      (fun x => h L b x r hr)).trans_eq
    dsimp [η]; ring
  obtain ⟨ht,hu,he'⟩ := norm_orderedSweep_replace q s l (fun u => (hq u).2) (fun u => (hs u).2) η he
  refine ⟨fun u => ⟨(hq u).1,(hq u).2,(hs u).1,(hs u).2,he u⟩,he',?_⟩
  let T := (l.map q).prod
  let U := (l.map s).prod
  change ‖star T*T - star U*U‖ ≤ 2*(l.length:ℝ)*η
  have eqn : star T*T - star U*U = star T*(T-U)+star (T-U)*U := by rw [star_sub T U,mul_sub,sub_mul]; abel
  rw [eqn]
  calc
    _ ≤ ‖star T*(T-U)‖+‖star (T-U)*U‖ := norm_add_le ..
    _ ≤ ‖star T‖*‖T-U‖ + ‖star (T-U)‖*‖U‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ 1*‖T-U‖ + ‖T-U‖*1 := by rw [norm_star T,norm_star (T-U)]; gcongr
    _ ≤ _ := by change ‖T-U‖ ≤ _ at he'; linarith

end TFIMCKG
